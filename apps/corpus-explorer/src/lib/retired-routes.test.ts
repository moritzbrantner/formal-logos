import { expect, test } from "bun:test";

import { retiredRouteTarget } from "./retired-routes";

const ID = "ee4ab504-c8fe-59bc-bc96-7cbeefed6410";

test("the moved answers page forwards with its query", () => {
  expect(retiredRouteTarget("/forest/assumptions/", `?goal=${ID}&preview=1`)).toEqual({
    href: `/answers/?goal=${ID}&preview=1`, moved: true, label: "Your answers",
  });
});

test("a retired view centred on a statement links that statement's page", () => {
  expect(retiredRouteTarget("/tree/", `?id=${ID}`)?.href).toBe(`/statements/${ID}/`);
  expect(retiredRouteTarget("/graph", `?view=focus&node=${ID}`)?.href).toBe(`/statements/${ID}/`);
  expect(retiredRouteTarget("/graph", `?node=${ID}`)?.moved).toBe(false);
  expect(retiredRouteTarget("/graph/", `?view=root&target=${ID}`)?.href).toBe(`/statements/${ID}/`);
});

test("other retired views link the home page; unknown paths are not legacy", () => {
  expect(retiredRouteTarget("/atlas/", "?view=cores")?.href).toBe("/");
  expect(retiredRouteTarget("/candidates/x/", "")?.href).toBe("/");
  expect(retiredRouteTarget("/tree/", "?id=not-a-uuid")?.href).toBe("/");
  expect(retiredRouteTarget("/statements/x/", "")).toBeNull();
  expect(retiredRouteTarget("/nextish", "")).toBeNull();
});
