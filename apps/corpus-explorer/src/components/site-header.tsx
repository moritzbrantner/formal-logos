import Link from "@/components/link";

import { ThemeSwitcher } from "@/components/theme-switcher";
import { DEFAULT_ROOT_STATEMENT_ID } from "@/lib/proposition-graph";

/** The Worldview Explorer's modes (#2220, #2236); follow-up modes add themselves here when they ship. */
const links = [
  { href: "/", label: "Propositions" },
  { href: "/investigation", label: "Investigation" },
  { href: "/arguments", label: "Arguments" },
  { href: "/cruxes", label: "Cruxes" },
  { href: "/answers", label: "Your answers" },
  { href: "/lexicon", label: "Lexicon" },
];

export function SiteHeader() {
  return (
    <header className="border-b border-[var(--line)]">
      <div className="mx-auto flex max-w-[96rem] items-center justify-between gap-4 px-5 py-4 sm:px-8">
        <Link className="font-serif text-2xl tracking-[-0.04em] text-[var(--ink)]" href="/">
          truth core
        </Link>
        <nav aria-label="Primary" className="flex min-w-0 flex-1 items-center gap-4 overflow-x-auto text-sm text-[var(--muted)] sm:gap-6">
          {links.map((link) => (
            <Link className="whitespace-nowrap transition hover:text-[var(--ink)]" href={link.href} key={link.href}>
              {link.label}
            </Link>
          ))}
        </nav>
        <details className="site-reference-menu">
          <summary>Reference</summary>
          <div>
            <Link href={`/statements/${DEFAULT_ROOT_STATEMENT_ID}`}>Root proposition</Link>
            <Link href="/case/god-exists">God’s existence: current case</Link>
            <Link href="/results">Results</Link>
            <Link href="/territory">Territory</Link>
            <Link href="/claims">Source readings</Link>
            <Link href="/sources">Sources</Link>
            <Link href="/definitions">Definitions</Link>
            <Link href="/disambiguations">Disambiguations</Link>
          </div>
        </details>
        <ThemeSwitcher />
      </div>
    </header>
  );
}
