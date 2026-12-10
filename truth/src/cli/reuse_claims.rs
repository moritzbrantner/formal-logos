//! `truth reuse-claims --base REV [--head REV]`: prose reuse claims in notes
//! and records changed since REV, checked against the Lean the same diff
//! changes ([`truth::reuse_claims`]). Advisory: unbacked claims print as
//! `scout: reuse:` lines and the command exits 0.

use super::{Accepts, Args, Command, Output, corpus_error, usage};
use truth::reuse_claims::{self, Evidence, Records, Tree};

pub const COMMAND: Command = Command {
    name: "reuse-claims",
    run,
};

fn run(args: &Args, operands: &[&str]) -> Output {
    let accepts = Accepts {
        revisions: true,
        ..Accepts::default()
    };
    args.simple(operands, 0, false, accepts)?;
    let Some(base) = args.frontier.base.as_deref() else {
        return Err(usage("reuse-claims requires --base REV"));
    };
    let head_revision = args.frontier.head.as_deref();
    let checkout = args.root.clone();
    let changed =
        reuse_claims::changed_paths(&checkout, base, head_revision).map_err(corpus_error)?;
    let base_tree = Tree::Revision {
        checkout: checkout.clone(),
        revision: base.to_owned(),
    };
    let head_tree = match head_revision {
        Some(revision) => Tree::Revision {
            checkout: checkout.clone(),
            revision: revision.to_owned(),
        },
        None => Tree::Worktree(checkout.clone()),
    };
    let (prose, lean) = reuse_claims::collect(&changed, &base_tree, &head_tree);
    let declared = reuse_claims::base_declarations(&checkout, base).map_err(corpus_error)?;
    let records = Records::new(&head_tree, &base_tree);
    let resolve = |token: &str| records.resolve(token);
    let subject = |token: &str| records.subject(token);
    let evidence = Evidence {
        lean: &lean,
        declared: &declared,
        record: &resolve,
        subject: &subject,
    };
    let (claims, skipped) = reuse_claims::claims(&prose, &evidence);
    let (value, text) = reuse_claims::report(
        &claims,
        skipped,
        &lean,
        prose.len(),
        base,
        head_revision.unwrap_or("working tree"),
    );
    Ok((value, Some(text)))
}
