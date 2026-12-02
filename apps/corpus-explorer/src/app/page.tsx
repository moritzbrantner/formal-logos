import type { Metadata } from "next";

import "@fontsource-variable/inter";
import "@fontsource/jetbrains-mono/400.css";

import { getDeckCore } from "@/lib/worldview-deck-data";
import { WorldviewDeck } from "./worldview-deck";

export const metadata: Metadata = {
  title: "Worldview Explorer — Formal Logos",
  description: "Accept, reject or skip one proposition at a time and see what follows, what conflicts, and what each answer commits you to.",
};

/** Home page (#2220): the proposition deck. The epistemic frontier graph stays at /graph until #2236. */
export default function HomePage() {
  return <WorldviewDeck core={getDeckCore()} />;
}
