import Harness.Spec.Tools.WorkspaceRefinement
import Kernel.Spec.LinkMap
import Harness.Proofs.StartupDescriptorTables
import Harness.Spec.Channel.Harness.Workspace.Versions

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent
open X86.Machine Kernel.Spec.Platform Kernel.Spec.Layout Harness.Spec.Runtime _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Workspace (Inode Owner Request Attempt Op Access)

open KernelRamfs

private theorem FileDelta.correct {m m' : Ram} {x y : FsNames} {s : Workspace.State}
    {edit : Workspace.Edit} (h : FileDelta m m' x y s edit) (rep : RepresentsFs m s x)
    {i : Inode} {u : Slot} (hu : y.inode i = some u) :
    contents m' u = Workspace.applyEdit s.files edit i := by
  rcases h i u hu with ⟨old,_,delta⟩ | ⟨_,empty,_,sz,no⟩
  · have eq := rep.bytes i u old
    apply List.ext_getElem?
    intro j
    rw [delta]
    cases edit with
    | keep => exact congrArg (fun b : Bytes => b[j]?) eq
    | clear a => by_cases he : i = a <;> simp [Workspace.applyEdit, Workspace.put, he, eq]
    | patch a pos data =>
      by_cases he : i = a
      · subst a
        have len : size m u = (s.files i).length := by rw [← eq]; simp [contents]
        simp [Workspace.applyEdit, Workspace.put, Workspace.splice_byte, eq, len]
      · simp [Workspace.applyEdit, Workspace.put, he, eq]
  · have nil : contents m' u = [] := by simp [contents, sz]
    rw [nil]
    cases edit with
    | keep => exact empty.symm
    | clear a => by_cases he : i = a <;> simp [Workspace.applyEdit, Workspace.put, he, empty]
    | patch a pos data =>
      simp [Workspace.applyEdit, Workspace.put, no a pos data rfl, empty]

variable {r : KernelRun} {k l : Nat} {op : KernelOp} {s : Workspace.State} {x y : FsNames}

private theorem CopyAt.correct {rd : Workspace.Read} (c : CopyAt r k op x rd)
    (rep : RepresentsFs (fsRam r k) s x)
    (data : rd.data = Workspace.slice (s.files rd.file.inode) rd.file.pos rd.want) :
    op.returned r k = some rd.data := by
  obtain ⟨i,src,id,copy⟩ := c
  rw [data, ← rep.bytes _ _ id, KernelOp.returned, src]
  cases via : rd.via <;> rw [via] at copy
  case descriptor fd =>
    obtain ⟨⟨n,applied,_⟩,_,len,_,bytes⟩ := copy
    rw [applied]
    apply congrArg some
    apply List.ext_getElem
    · simp [Workspace.slice, contents, len]
    intro j hj _
    rw [List.length_ofFn] at hj
    simp only [List.getElem_ofFn, Workspace.slice, List.getElem_take, List.getElem_drop, contents]
    exact congrArg (fun b : Option UInt8 => b.getD 0) (bytes j hj)
  case image =>
    obtain ⟨_,_,applied,_,zero,len⟩ := copy
    rw [applied,zero,len]
    have full : (contents (fsRam r k) i).length ≤ size (fsRam r k) i := by simp [contents]
    simp [Workspace.slice, List.take_of_length_le full]

theorem KernelOpTransition.refines
    (tr : KernelOpTransition r k l op s x y) (rep : RepresentsFs (fsRam r k) s x) :
    RepresentsFs (fsRam r l) (Workspace.step s op.request) y ∧
    op.returned r k = (Workspace.observe s op.request).read?.map Workspace.Read.data := by
  refine ⟨⟨tr.inv,tr.table,fun _ _ h => tr.files.correct rep h⟩,?_⟩
  have c := tr.copy
  cases got : (Workspace.observe s op.request).read? with
  | none =>
    rw [got] at c
    change op.source = none at c
    rw [KernelOp.returned,c]
    cases op.applied with
    | none => rfl
    | some a => cases a <;> rfl
  | some rd =>
    rw [got] at c
    apply CopyAt.correct c rep
    simp only [Workspace.observe, Workspace.Event.read?] at got
    split at got
    · rename_i _ _ _ _ ht
      cases got
      rw [ht]
    · rename_i _ _ _ _ ht
      cases got
      rw [ht]
    · contradiction

variable {init : Workspace.Initial} {reqs : List Request} {ops : List KernelOp}

theorem checkpoint_snoc (k : Nat) (pre : List KernelOp) (a : KernelOp) :
    checkpoint k (pre ++ [a]) = a.finish := by simp [checkpoint]

theorem replayFs_snoc (init : Workspace.Initial) (pre : List KernelOp) (a : KernelOp) :
    replayFs init (pre ++ [a]) = Workspace.step (replayFs init pre) a.request := by
  simp [replayFs, Workspace.run]

theorem kernelInduction {P : List KernelOp → Prop} (base : P [])
    (step : ∀ pre a post, ops = pre ++ a :: post → P pre → P (pre ++ [a]))
    {pre : List KernelOp} (sub : pre <+: ops) : P pre := by
  rw [← List.reverse_reverse pre] at sub ⊢
  generalize pre.reverse = xs at sub ⊢
  induction xs with
  | nil => exact base
  | cons a xs ih =>
    rw [List.reverse_cons] at sub ⊢
    obtain ⟨tail,eq⟩ := sub
    rw [List.append_assoc, List.singleton_append] at eq
    exact step _ _ _ eq.symm (ih ⟨_,eq⟩)

theorem kernelPrefixes {names : Nat → FsNames}
    (boot : RepresentsFs (fsRam r k) (Workspace.boot init) (names k))
    (steps : ∀ pre a post, ops = pre ++ a :: post →
      KernelOpTransition r (checkpoint k pre) a.finish a (replayFs init pre)
        (names (checkpoint k pre)) (names a.finish))
    {pre : List KernelOp} (sub : pre <+: ops) :
    RepresentsFs (fsRam r (checkpoint k pre)) (replayFs init pre) (names (checkpoint k pre)) := by
  refine kernelInduction (P := fun z => RepresentsFs (fsRam r (checkpoint k z))
    (replayFs init z) (names (checkpoint k z))) boot ?_ sub
  intro prev a post part ih
  rw [checkpoint_snoc, replayFs_snoc]
  exact ((steps prev a post part).refines ih).1

theorem KernelTraceRefines.simulates (tr : KernelTraceRefines r k l init reqs ops) :
    (∀ pre, pre <+: ops → SimulatesFs (fsRam r (checkpoint k pre)) (replayFs init pre)) ∧
    SimulatesFs (fsRam r l) (Workspace.run (Workspace.boot init) reqs) := by
  obtain ⟨names,b,steps,_,table,inv,stable⟩ := tr.cert
  refine ⟨fun _ sub => ⟨_,kernelPrefixes b steps sub⟩,?_⟩
  rw [← tr.driven]
  have rep := kernelPrefixes b steps List.prefix_rfl
  exact ⟨_,inv,table,fun i u h => (stable u).trans (rep.bytes i u h)⟩

theorem KernelTraceRefines.event (tr : KernelTraceRefines r k l init reqs ops)
    {pre post : List KernelOp} (part : ops = pre ++ op :: post) :
    let e := Workspace.observe (replayFs init pre) op.request
    (∃ tail, Workspace.events (Workspace.boot init) reqs = fsEvents init pre ++ e :: tail) ∧
    op.applied = e.op ∧ op.returned r (checkpoint k pre) = e.read?.map Workspace.Read.data := by
  obtain ⟨_,b,steps,_⟩ := tr.cert
  have t := steps pre op post part
  have rep := kernelPrefixes b steps (show pre <+: ops from ⟨_,part.symm⟩)
  refine ⟨?_,t.active,(t.refines rep).2⟩
  rw [← tr.driven, part, List.map_append, List.map_cons, Workspace.events_append, Workspace.events]
  exact ⟨_,rfl⟩

theorem KernelOpTransition.appliedOfOk (tr : KernelOpTransition r k l op s x y)
    (rep : RepresentsFs (fsRam r k) s x) {a : Attempt}
    (attempt : op.request.attempt = some a) (ok : a.ok = true) :
    op.applied = some a.op := by
  obtain ⟨_,_,_,who,_⟩ := tr.issued _ attempt
  have live : op.request.owner = .tools ∨ s.table.live op.request.owner = true := by
    cases eq : op.request <;> try exact Or.inl rfl
    rw [eq] at who
    exact (rep.table.processes _ _ who).2
  rw [tr.active]
  change Workspace.action s.table op.request = some a.op
  rcases live with tools | child
  · simp [Workspace.action,attempt,ok,tools]
  · simp [Workspace.action,attempt,ok,child]

theorem KernelTraceRefines.readBuffer (tr : KernelTraceRefines r k l init reqs ops)
    {pre post : List KernelOp} (part : ops = pre ++ op :: post) {fd want : Nat}
    (ok : op.applied = some (.read fd want)) :
    op.returned r (checkpoint k pre) = some (op.readBuffer r) ∧
    ∃ rd, (Workspace.observe (replayFs init pre) op.request).read? = some rd ∧
      rd.via = .descriptor fd ∧ rd.want = min want chunkMax ∧
      rd.data = op.readBuffer r := by
  obtain ⟨_,_,steps,_⟩ := tr.cert
  have hit : op.source.isSome = true := (steps _ _ _ part).resolved _ ok
  have eq : op.returned r (checkpoint k pre) = some (op.readBuffer r) := by
    obtain ⟨i,src⟩ := Option.isSome_iff_exists.mp hit
    rw [KernelOp.returned,ok,src]
    rfl
  obtain ⟨_,active,got⟩ := tr.event part
  obtain ⟨rd,read,bytes⟩ := Option.map_eq_some_iff.mp (got.symm.trans eq)
  refine ⟨eq,rd,read,?_,?_,bytes⟩
  all_goals
    rw [Workspace.Event.read?,← active,ok] at read
    cases target : (Workspace.observe (replayFs init pre) op.request).target <;>
      rw [target] at read <;> cases read <;> rfl

theorem KernelTraceRefines.syscall (tr : KernelTraceRefines r k l init reqs ops)
    {j : Nat} {p : Fin 16} (lo : k ≤ j) (hi : j < l) (entry : WorkspaceEntry r j p) :
    ∃ pre a post t, ops = pre ++ a :: post ∧ a.entry = j ∧ a.caller = p ∧
      a.request.attempt = some t ∧
      (r.state j).cpu.GPR[0].toNat = nr t.op ∧
      ArgsAt (fsRam r j) p (r.state j).cpu.GPR[7] (r.state j).cpu.GPR[6]
        (r.state j).cpu.GPR[2] t.op ∧
      ResultAt (r.state a.finish).cpu.GPR[0].toNat t ∧
      (t.ok = true → a.applied = some t.op) := by
  obtain ⟨a,mem,ej,cp,att⟩ := tr.complete j p lo hi entry
  obtain ⟨pre,post,part⟩ := List.append_of_mem mem
  obtain ⟨t,eq⟩ := Option.isSome_iff_exists.mp att
  obtain ⟨_,b,steps,_⟩ := tr.cert
  have step := steps _ _ _ part
  have rep := kernelPrefixes b steps (show pre <+: ops from ⟨_,part.symm⟩)
  obtain ⟨_,_,_,_,num,args,_,_,ret,_⟩ := step.issued _ eq
  subst j p
  exact ⟨pre,a,post,t,part,rfl,rfl,eq,num,args,ret,step.appliedOfOk rep eq⟩

end JobChannel.HTTPS.Agent
