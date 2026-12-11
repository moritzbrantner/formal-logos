import type { Metadata } from "next";

import { getCruxMap } from "@/lib/cruxes-data";
import { CruxMapView } from "./content";

export const metadata: Metadata = {
  title: "Cruxes — Formal Logos",
  description: "The open premises that the routes to God’s existence and the divine attributes share, each with its chain, formal status, recorded judgment, rivals, angles tried and next test.",
};

/** The crux map of the current research focus (owner direction, 2026-12-11). */
export default function CruxesPage() {
  return <CruxMapView view={getCruxMap()} />;
}
