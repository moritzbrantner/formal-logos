import NextLink from "next/link";
import type { ComponentProps } from "react";

/**
 * `next/link` without prefetching (#2364). On the static Pages export a
 * prefetch fetched the per-segment flight files of every visible link, yet a
 * click still fetched the page's `index.txt`; the segment files were a second
 * copy of every page's payload that only prefetching read. Navigation stays a
 * client-side transition through `index.txt`. A link may still opt in with
 * `prefetch`.
 */
export default function Link(props: ComponentProps<typeof NextLink>) {
  return <NextLink prefetch={false} {...props} />;
}
