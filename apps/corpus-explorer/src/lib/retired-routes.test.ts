import { expect, test } from "bun:test";

import { resolveRetiredNode, retiredRouteTarget } from "./retired-routes";

const ID = "ee4ab504-c8fe-59bc-bc96-7cbeefed6410";

test("the moved answers page forwards with its query", () => {
  expect(retiredRouteTarget("/forest/assumptions/", `?goal=${ID}&preview=1`)).toEqual({
    href: `/answers/?goal=${ID}&preview=1`, moved: true, label: "Your answers",
  });
});

test("a retired view keeps the record it was centred on for resolution", () => {
  expect(retiredRouteTarget("/tree/", `?id=${ID}`)?.nodeId).toBe(ID);
  expect(retiredRouteTarget("/graph", `?view=focus&node=${ID}`)?.nodeId).toBe(ID);
  expect(retiredRouteTarget("/graph/", `?view=root&target=${ID}`)?.nodeId).toBe(ID);
  expect(retiredRouteTarget("/graph", `?node=${ID}`)?.moved).toBe(false);
});

test("a statement links its page, an inference its output statement, anything else home", () => {
  const STATEMENT = ID;
  const INFERENCE = "0a1b2c3d-0000-4000-8000-000000000001";
  const UNKNOWN = "0a1b2c3d-0000-4000-8000-000000000002";
  const outputs = { [INFERENCE]: STATEMENT };
  const isStatement = (id: string) => id === STATEMENT;
  expect(resolveRetiredNode(STATEMENT, outputs, isStatement).href).toBe(`/statements/${STATEMENT}/`);
  expect(resolveRetiredNode(INFERENCE, outputs, isStatement).href).toBe(`/statements/${STATEMENT}/`);
  expect(resolveRetiredNode(UNKNOWN, outputs, isStatement).href).toBe("/");
  expect(resolveRetiredNode(INFERENCE, {}, isStatement).href).toBe("/");
});

test("other retired views link the home page; unknown paths are not legacy", () => {
  expect(retiredRouteTarget("/atlas/", "?view=cores")?.href).toBe("/");
  expect(retiredRouteTarget("/candidates/x/", "")?.href).toBe("/");
  expect(retiredRouteTarget("/tree/", "?id=not-a-uuid")).toEqual({ href: "/", moved: false, label: "The Worldview Explorer" });
  expect(retiredRouteTarget("/statements/x/", "")).toBeNull();
  expect(retiredRouteTarget("/nextish", "")).toBeNull();
});
