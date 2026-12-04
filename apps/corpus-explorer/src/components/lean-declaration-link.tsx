import { leanIndex } from "@/lib/lean-source";
import { sourceUrl } from "@/lib/site-state";

/** A Lean declaration name, linked to its source line when the build-time index locates it. */
export function LeanDeclarationLink({ name, className = "" }: { name: string; className?: string }) {
  const lean = leanIndex().get(name);
  if (!lean) return <span className={`font-mono text-xs break-all ${className}`}>{name}</span>;
  return (
    <a
      className={`link-quiet font-mono text-xs break-all ${className}`}
      href={lean.sourceUrl ?? sourceUrl(lean.file, lean.line)}
      rel="noreferrer"
      target="_blank"
      title={`${lean.file}:${lean.line}`}
    >
      {name} ↗
    </a>
  );
}
