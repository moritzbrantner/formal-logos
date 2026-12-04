import Link from "@/components/link";

import { RetiredRouteNotice } from "./retired-route-notice";

export default function NotFound() {
  return <article className="max-w-3xl">
    <h1 className="font-serif text-4xl">Page not found</h1>
    <RetiredRouteNotice />
    <p className="mt-4">
      Start from the <Link className="link-quiet" href="/">Worldview Explorer</Link>, review{" "}
      <Link className="link-quiet" href="/answers">your answers</Link>, or look a term up in the{" "}
      <Link className="link-quiet" href="/lexicon">lexicon</Link>.
    </p>
  </article>;
}
