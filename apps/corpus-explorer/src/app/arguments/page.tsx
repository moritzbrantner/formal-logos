import type { Metadata } from "next";

import "@fontsource-variable/inter";
import "@fontsource/jetbrains-mono/400.css";

import { ArgumentWalkthrough } from "./argument-walkthrough";

export const metadata: Metadata = {
  title: "Arguments — Formal Logos",
  description: "Walk through a recorded argument one premise at a time, or explore its premise tree, and see where your answers leave its route and conclusion.",
};

/** Argument mode (#2233): a guided walkthrough and an interactive premise tree over the recorded checked routes. */
export default function ArgumentsPage() {
  return <ArgumentWalkthrough />;
}
