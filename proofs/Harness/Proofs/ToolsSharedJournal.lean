import Harness.Proofs.ToolsSharedTrip
import Harness.Proofs.ToolsSharedHandles

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86.Machine Kernel.Spec.Platform Kernel.Spec.Layout Harness.Spec.Runtime
open _root_.JobChannel.Harness KernelRamfs
open _root_.JobChannel.Harness.Workspace (Inode Owner Request Attempt Op Edit)

variable {r : KernelRun} {k l j : Nat} {m m' : Ram} {s : Workspace.State}
  {x y : FsNames} {op : KernelOp} {i : Inode} {u : Slot} {e : Edit}
  {req : Request} {ops : List KernelOp} {init : Workspace.Initial}

variable {pre post : List KernelOp} {names : Nat → FsNames} {reqs : List Request}
  {p : Fin 16}

def Silent (r : KernelRun) (j : Nat) :=
  let c := (r.state j).cpu
  let next := (r.state (j+1)).cpu
  c.CPL ≠ 3 ∨ next.CPL ≠ 0 ∨ next.RIP ≠ 0x207070 ∨
  ∀ p, c.CR3 = c6iMetalLayout.slotPml4 p →
    procUid c.external p ≠ UID_TOOLS ∨
    (c.GPR[0].toNat ∉ [4,8,10,11,12,14,15,22,23] ∧
      (c.GPR[0].toNat ∉ [0,1,5,6,28] ∨
        ∀ f : Fin 32, f.val = c.GPR[7].toNat → ∀ o : Fin 128,
          fdNum c.external p f = o.val + 1 →
          ofRefs c.external o = 0 ∨ (kind c.external o ≠ 1 ∧ kind c.external o ≠ 2)))

theorem Silent.excludes (h : Silent r j) (hit : WorkspaceEntry r j p) : False := by
  obtain ⟨⟨ring,root,inside,ip⟩,uid,calls⟩ := hit
  rcases h with no | no | no | role
  · exact no ring
  · exact no inside
  · exact no ip
  obtain ⟨off,other⟩ := (role p root).resolve_left (fun ne => ne uid)
  obtain ⟨io,f,o,fd,lookup,live,kind⟩ := calls.resolve_left off
  rcases (other.resolve_left (fun no => no io)) f fd o lookup with dead | wrong
  · omega
  · exact wrong.2 (kind.resolve_left wrong.1)

def Gap (r : KernelRun) (k l : Nat) := ∀ j, k ≤ j → j < l → Silent r j

theorem sameCaller {q : Fin 16} (first : Entered r j p) (second : Entered r j q) : p = q := by
  have unique : ∀ p q, c6iMetalLayout.slotPml4 p = c6iMetalLayout.slotPml4 q → p = q := by decide
  exact unique p q (first.2.1.symm.trans second.2.1)

def Covers (r : KernelRun) (k l : Nat) (ops : List KernelOp) :=
  ∀ j p, k ≤ j → j < l → WorkspaceEntry r j p →
    ∃ a ∈ ops, a.entry = j ∧ a.caller = p ∧ a.request.attempt.isSome = true

structure Boundary (r : KernelRun) (k : Nat) (pre : List KernelOp) (op : KernelOp)
    (s : Workspace.State) (x y : FsNames) : Prop where
  order : k ≤ op.entry
  prior : Gap r k op.entry
  event : Occurrence r pre op x
  rest : Gap r (op.entry + (if op.request.attempt.isSome then 1 else 0)) op.finish
  label : op.applied = accepted op.request
  mode : (op.applied.map (Rights (fsRam r k))).getD True
  inv : RamfsConcreteInv (fsRam r op.finish)
  table : TableAt (fsRam r op.finish) (Workspace.step s op.request).table y
  activation : Activation s.table x y
  disk : DiskChange r k op s x y (Workspace.observe s op.request).edit
  copy : KernelCopy r k op

theorem Boundary.time (b : Boundary r k pre op s x y) : op.entry ≤ op.finish := by
  have event := b.event
  unfold Occurrence at event
  split at event
  · obtain ⟨_,call⟩ := event
    exact Nat.le_of_lt call.kernel.order
  · split at event
    · obtain ⟨_,span⟩ := event
      exact span.user.time
    · exact event

theorem Boundary.covers (b : Boundary r k pre op s x y) : Covers r k op.finish [op] := by
  intro j p lo hi hit
  by_cases earlier : j < op.entry
  · exact ((b.prior j lo earlier).excludes hit).elim
  have gap := b.rest
  cases eq : op.request.attempt with
  | none =>
    rw [eq] at gap
    exact ((gap j (show op.entry + 0 ≤ j by omega) hi).excludes hit).elim
  | some a =>
    rw [eq] at gap
    by_cases later : op.entry < j
    · exact ((gap j (show op.entry+1 ≤ j by omega) hi).excludes hit).elim
    obtain rfl : j = op.entry := by omega
    obtain ⟨_,call⟩ := b.event.trip eq
    exact ⟨op,List.mem_cons_self,rfl,sameCaller call.kernel.entered hit.1,by rw [eq]; rfl⟩

theorem Boundary.transition (b : Boundary r k pre op s x y) (rep : RepresentsFs (fsRam r k) s x)
    (clock : Clocked s x) :
    KernelOpTransition r k op.finish op s x y ∧ Clocked (Workspace.step s op.request) y := by
  have current := b.event.current rep b.label
  have issuer := b.event.issuer current
  obtain ⟨access,target⟩ := editAccess rep clock current issuer
  have pages := b.disk.log rep b.inv
  have links := b.activation.references rep clock current issuer b.table pages
  have copy := b.copy.transfer rep.inv
  refine ⟨⟨⟨b.order,b.time,rfl⟩,b.event.issued,current,?_,b.inv,b.table,links.delta,access,
    pages.files clock target,copy.projects rep current issuer,by intro a eq; cases a <;> exact copy.resolved _ eq⟩,pages.clock clock target⟩
  intro act ap
  have mode := b.mode
  rw [ap] at mode
  exact Rights.checked mode rep.inv

inductive History (r : KernelRun) (k : Nat) (init : Workspace.Initial) (names : Nat → FsNames) :
    List Request → List KernelOp → Prop where
  | empty : History r k init names [] []
  | push {reqs : List Request} {pre : List KernelOp} {op : KernelOp} :
      History r k init names reqs pre →
      Boundary r (checkpoint k pre) pre op (replayFs init pre)
        (names (checkpoint k pre)) (names op.finish) →
      History r k init names (reqs ++ [op.request]) (pre ++ [op])

def Every (P : List KernelOp → KernelOp → Prop) (ops : List KernelOp) :=
  ∀ pre a post, ops = pre ++ a :: post → P pre a

theorem everyPush {P : List KernelOp → KernelOp → Prop} (prior : Every P pre) (last : P pre op) :
    Every P (pre ++ [op]) := by
  intro xs a ys split
  rw [← List.reverse_reverse ys] at split
  generalize ys.reverse = zs at split
  cases zs with
  | nil =>
    rw [List.reverse_nil] at split
    have eq := congrArg List.reverse split
    simp only [List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append,
      List.cons.injEq] at eq
    obtain ⟨rfl,eq⟩ := eq
    have same := congrArg List.reverse eq
    rw [List.reverse_reverse,List.reverse_reverse] at same
    exact same ▸ last
  | cons z zs =>
    rw [List.reverse_cons,← List.cons_append,← List.append_assoc] at split
    have eq := congrArg List.reverse split
    simp only [List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append,
      List.cons.injEq] at eq
    have same := congrArg List.reverse eq.2
    simpa using (prior xs a zs.reverse (by simpa using same))

theorem History.labels (h : History r k init names reqs ops) : ops.map KernelOp.request = reqs := by
  induction h with
  | empty => rfl
  | push _ _ ih => simp [ih]

theorem History.covers (h : History r k init names reqs ops) :
    Covers r k (checkpoint k ops) ops := by
  induction h with
  | empty =>
    intro j _ lo hi _
    change j < k at hi
    omega
  | @push reqs pre a _ b ih =>
    rw [checkpoint_snoc]
    intro j p lo hi hit
    by_cases early : j < checkpoint k pre
    · obtain ⟨u,mem,ok⟩ := ih j p lo early hit
      exact ⟨u,List.mem_append_left _ mem,ok⟩
    · obtain ⟨u,mem,ok⟩ := b.covers j p (by omega) hi hit
      exact ⟨u,List.mem_append_right _ mem,ok⟩

theorem History.events (h : History r k init names reqs ops) :
    Every (fun pre a => Occurrence r pre a (names (checkpoint k pre))) ops := by
  induction h with
  | empty => intro _ _ _ eq; simp at eq
  | push _ b ih => exact everyPush ih b.event

theorem History.replay (h : History r k init names reqs ops)
    (start : RepresentsFs (fsRam r k) (Workspace.boot init) (names k))
    (fresh : Clocked (Workspace.boot init) (names k)) :
    RepresentsFs (fsRam r (checkpoint k ops)) (replayFs init ops) (names (checkpoint k ops)) ∧
    Clocked (replayFs init ops) (names (checkpoint k ops)) ∧
    Every (fun pre a => KernelOpTransition r (checkpoint k pre) a.finish a (replayFs init pre)
      (names (checkpoint k pre)) (names a.finish)) ops := by
  induction h with
  | empty => exact ⟨start,fresh,by intro _ _ _ eq; simp at eq⟩
  | push _ b ih =>
    obtain ⟨rep,clock,steps⟩ := ih
    obtain ⟨tr,next⟩ := b.transition rep clock
    rw [checkpoint_snoc,replayFs_snoc]
    exact ⟨(tr.refines rep).1,next,everyPush steps tr⟩

end JobChannel.HTTPS.Agent.ToolsShared
