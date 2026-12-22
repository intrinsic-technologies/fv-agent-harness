import Harness.Proofs.ToolsSharedResolve

noncomputable section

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

def amount (r : KernelRun) (op : KernelOp) := (r.state op.finish).cpu.GPR[0].toNat

structure FileRead (r : KernelRun) (k : Nat) (op : KernelOp)
    (fd count : Nat) (f : Fin 32) (o : Fin 128) (u : Slot) : Prop where
  source : op.source = some u
  number : f.val = fd
  descriptor : FileFd (fsRam r k) op.caller f o
  regular : kind (fsRam r k) o = 1
  id : obj (fsRam r k) o = u.val
  access : flags (fsRam r k) o % 4 ≠ 1
  countEq : amount r op = min (min count chunkMax) (size (fsRam r k) u - offset (fsRam r k) o)
  copy : UserBytes (fsRam r op.finish) op.caller (r.state op.entry).cpu.GPR[6]
    (List.ofFn fun j : Fin (amount r op) => byte (fsRam r k) u (offset (fsRam r k) o + j.val))

def TransferAt (r : KernelRun) (k : Nat) (op : KernelOp) :=
  match op.applied with
  | some (.read fd n) => ∃ f o u, FileRead r k op fd n f o u
  | some (.exec path _) => ∃ u, op.source = some u ∧ AtPath (fsRam r k) path u
  | _ => op.source = none

def ProjectsCopy (r : KernelRun) (k : Nat) (op : KernelOp) (x : FsNames) (s : Workspace.State) :=
  match (Workspace.observe s op.request).read? with
  | some rd => CopyAt r k op x rd
  | none => op.source = none

theorem FileRead.project {fd n : Nat} {f : Fin 32} {o : Fin 128}
    (rep : RepresentsFs (fsRam r k) s x) (cur : Current s op) (who : Issuer x op)
    (ap : op.applied = some (.read fd n)) (rd : FileRead r k op fd n f o u) :
    ProjectsCopy r k op x s := by
  have process : x.process op.request.owner = some op.caller := by
    have := who _ ap
    revert this; cases op.request <;> exact fun h => h
  have table := rep.table
  obtain ⟨d,atFd⟩ := table.covered _ _ process f o rd.descriptor
  have slot := (table.slots _ _ process fd d).mpr ⟨f,o,rd.number,atFd,rd.descriptor⟩
  obtain ⟨file,v,desc,idx,opened⟩ := table.opened _ _ process f o d rd.descriptor atFd
  have same : v = u := Fin.ext (opened.1.symm.trans rd.id)
  subst v
  have pos := opened.2.2.1 rd.regular
  have read := opened.2.2.2.2.1.mpr rd.access
  have look : s.table.get op.request.owner fd = some file := by
    rw [Workspace.Table.get,slot,Option.bind_some,desc]
  have resolve : Workspace.resolve s op.request.owner (some (.read fd n)) = some ⟨file,false⟩ := by
    rw [Workspace.resolve,look]
    change (if file.flags.read then some _ else none) = _
    rw [read]; rfl
  unfold ProjectsCopy Workspace.observe
  simp only [← show op.applied = _ from cur,ap,resolve]
  refine ⟨u,rd.source,idx,⟨n,ap,rfl⟩,⟨f,o,rd.number,process,rd.descriptor,rd.regular,rd.id,pos⟩,
    ?_,?_,?_⟩
  · have := rd.countEq
    rw [pos] at this
    exact this
  · intro nonzero
    obtain ⟨lo,hi,_⟩ := rd.copy (amount r op - 1) (by
      rw [List.length_ofFn]
      change amount r op ≠ 0 at nonzero
      omega)
    change _ ∧ _ + amount r op ≤ _
    exact ⟨lo,by change amount r op ≠ 0 at nonzero; omega⟩
  · intro j hj
    have written := (rd.copy j (by rw [List.length_ofFn]; exact hj)).2.2
    rw [List.getElem_ofFn,pos] at written
    exact written

theorem projectImage {path : Workspace.Name} {args : List Bytes}
    (rep : RepresentsFs (fsRam r k) s x) (cur : Current s op)
    (ap : op.applied = some (.exec path args)) (src : op.source = some u)
    (hit : AtPath (fsRam r k) path u) : ProjectsCopy r k op x s := by
  have live : inoId (fsRam r k) u ≠ 0 := by
    cases hit with
    | root => rw [rep.inv.root.1]; decide
    | child _ _ link => exact link.2.1
  obtain ⟨i,idx⟩ := rep.table.allLive _ live
  have look := (rep.table.paths path i).mpr ⟨u,idx,hit⟩
  have resolve : Workspace.resolve s op.request.owner (some (.exec path args)) =
      some ⟨⟨i,path,{},0⟩,false⟩ := by rw [Workspace.resolve,Workspace.existing,look]; rfl
  unfold ProjectsCopy Workspace.observe
  simp only [← show op.applied = _ from cur,ap,resolve]
  refine ⟨u,src,idx,path,args,ap,hit,rfl,?_⟩
  change (s.files i).length = _
  rw [← rep.bytes _ _ idx,contents,List.length_ofFn]

theorem TransferAt.projects (rep : RepresentsFs (fsRam r k) s x) (cur : Current s op)
    (who : Issuer x op) (h : TransferAt r k op) : ProjectsCopy r k op x s := by
  unfold TransferAt at h
  cases ap : op.applied with
  | none =>
    unfold ProjectsCopy Workspace.observe
    rw [← show op.applied = _ from cur,ap]
    rw [ap] at h
    exact h
  | some act =>
    rw [ap] at h
    cases act
    case read =>
      obtain ⟨_,_,_,rd⟩ := h
      exact rd.project rep cur who ap
    case exec =>
      obtain ⟨_,src,hit⟩ := h
      exact projectImage rep cur ap src hit
    all_goals
      unfold ProjectsCopy Workspace.observe
      rw [← show op.applied = _ from cur,ap]
      exact h

theorem TransferAt.resolved (h : TransferAt r k op) (act : Op) (ap : op.applied = some act) :
    match act with
    | .read .. | .exec .. => op.source.isSome = true
    | _ => op.source = none := by
  unfold TransferAt at h
  rw [ap] at h
  cases act <;> try exact h
  case read =>
    obtain ⟨_,_,_,rd⟩ := h
    rw [rd.source]; rfl
  case exec =>
    obtain ⟨_,src,_⟩ := h
    rw [src]; rfl

end JobChannel.HTTPS.Agent.ToolsShared
