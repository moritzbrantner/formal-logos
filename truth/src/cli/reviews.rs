//! `truth reviews (check | TARGET...)`: the committed reviews of earlier PRs
//! (`docs/reviews/`, owner direction 2026-12-10) that name a record.
//!
//! A TARGET is any record id, legacy id or label, the first eight hex digits
//! of a uuid (also of a lexicon entry), or a lexicon word, whose entries are
//! then the targets. `check` validates the review files' front matter.

use super::{Args, Command, Output, input_error, resolve_exact, unknown, usage};
use serde_json::json;
use truth::{Corpus, reviews};

pub const COMMAND: Command = Command {
    name: "reviews",
    run,
};

/// Default number of review files the text lists.
const DEFAULT_LIMIT: usize = 12;

fn run(args: &Args, operands: &[&str]) -> Output {
    if args.research.all || args.research.related.is_some() || args.research.frontier.is_some() {
        return Err(usage("reviews takes --limit N only"));
    }
    match operands {
        [] => Err(usage("reviews requires check or at least one TARGET")),
        ["check"] => {
            let (count, problems) = reviews::check(&args.root)
                .map_err(|message| input_error(reviews::DIRECTORY, message))?;
            let summary = format!(
                "{count} review files in {}; {} format problems",
                reviews::DIRECTORY,
                problems.len()
            );
            let value = json!({"ok": problems.is_empty(), "files": count, "problems": problems,
                               "required": reviews::REQUIRED, "kinds": reviews::KINDS});
            if problems.is_empty() {
                return Ok((value, Some(summary)));
            }
            let mut text: Vec<String> = problems.iter().map(|p| format!("error: {p}")).collect();
            text.push(summary);
            Err((
                1,
                json!({"code": "review_format", "message": text.join("\n"), "problems": problems}),
            ))
        }
        targets => {
            let corpus = Corpus::load(&args.root).map_err(|error| {
                (
                    1,
                    json!({"code": error.code, "path": error.path, "message": error.message}),
                )
            })?;
            let aliases = corpus.aliases();
            let mut ids: Vec<(String, String)> = Vec::new();
            for &token in targets {
                ids.extend(resolve_token(args, &corpus, &aliases, token)?);
            }
            let pairs: Vec<(&str, &str)> = ids
                .iter()
                .map(|(id, role)| (id.as_str(), role.as_str()))
                .collect();
            let found = reviews::mentioning(&args.root, &reviews::targets(&corpus, &pairs))
                .map_err(|message| input_error(reviews::DIRECTORY, message))?;
            let limit = args
                .research
                .limit
                .and_then(|limit| usize::try_from(limit).ok())
                .filter(|limit| *limit > 0)
                .unwrap_or(DEFAULT_LIMIT);
            let text = reviews::format_mentions(&found, limit, usize::MAX);
            let value = json!({"targets": ids.iter().map(|(id, role)| json!({"id": id, "role": role})).collect::<Vec<_>>(),
                               "boundary": reviews::BOUNDARY, "review_mentions": found});
            Ok((value, Some(aliases.humanize(text.trim_start_matches('\n')))))
        }
    }
}

/// The (id, role) pairs a command-line token names.
fn resolve_token(
    args: &Args,
    corpus: &Corpus,
    aliases: &truth::identity::Aliases,
    token: &str,
) -> Result<Vec<(String, String)>, super::Failure> {
    if let Some(id) = resolve_exact(aliases, token, None)? {
        return Ok(vec![(id, "target".to_owned())]);
    }
    let lower = token.to_lowercase();
    let hex = lower.len() >= 8 && lower.bytes().all(|b| b.is_ascii_hexdigit() || b == b'-');
    if hex || truth::identity::is_uuid(&lower) {
        // A full uuid matches by its first eight digits (what reviews cite);
        // a shorter prefix matches every id that starts with it.
        let prefix = if truth::identity::is_uuid(&lower) {
            &lower[..8]
        } else {
            lower.as_str()
        };
        let mut matches: Vec<String> = corpus_ids(corpus)
            .into_iter()
            .filter(|id| id.starts_with(prefix))
            .collect();
        if let Some(loaded) = truth::lexicon::load(&args.root).ok().flatten() {
            matches.extend(
                loaded
                    .lexicon
                    .entries
                    .iter()
                    .filter(|entry| entry.id.starts_with(prefix))
                    .map(|entry| entry.id.clone()),
            );
        }
        if matches.is_empty() {
            matches.push(lower.clone());
        }
        matches.sort();
        matches.dedup();
        return Ok(matches
            .into_iter()
            .map(|id| (id, "target".to_owned()))
            .collect());
    }
    if let Some(loaded) = truth::lexicon::load(&args.root).ok().flatten()
        && let Some((lemma, entries)) = loaded.lexicon.resolve_word(&lower)
    {
        return Ok(entries
            .into_iter()
            .map(|index| {
                let entry = &loaded.lexicon.entries[index];
                (
                    entry.id.clone(),
                    format!("lexicon entry '{lemma}' [{}]", entry.class),
                )
            })
            .collect());
    }
    Err(unknown(&format!(
        "{token:?} names no record, id prefix or lexicon word"
    )))
}

fn corpus_ids(corpus: &Corpus) -> Vec<String> {
    truth::all_kinds()
        .iter()
        .flat_map(|kind| corpus.records(kind))
        .filter_map(|record| record.get("id").and_then(serde_json::Value::as_str))
        .map(str::to_owned)
        .collect()
}
