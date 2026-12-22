import Harness.Proofs.ToolsSharedFiles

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

variable {path : Workspace.Name} {p : Fin 16} {fd : Nat} {handle : Workspace.Handle}
  {binding : Workspace.Binding}

theorem descriptor (rep : RepresentsFs m s x) (who : x.process req.owner = some p)
    (look : s.table.get req.owner fd = some handle) :
    ∃ (f : Fin 32) (o : Fin 128) (u : Slot), f.val = fd ∧ FileFd m p f o ∧
      x.inode handle.inode = some u ∧ Opened m o u handle := by
  unfold Workspace.Table.get at look
  obtain ⟨d,slot,found⟩ := Option.bind_eq_some_iff.mp look
  obtain ⟨f,o,num,id,access⟩ := (rep.table.slots _ _ who _ _).mp slot
  obtain ⟨h,i,desc,idx,opened⟩ := rep.table.opened _ _ who _ _ _ access id
  cases Option.some.inj (found.symm.trans desc)
  exact ⟨f,o,i,num,access,idx,opened⟩

theorem pathSlot (rep : RepresentsFs m s x) (look : s.table.lookup path = some i)
    (id : x.inode i = some u) : AtPath m path u := by
  obtain ⟨v,slot,hit⟩ := (rep.table.paths path i).mp look
  cases Option.some.inj (id.symm.trans slot)
  exact hit

def Issuer (x : FsNames) (op : KernelOp) :=
  ∀ act, op.applied = some act → (match op.request, act with
    | .direct _ _, .exec .. => op.caller.val ≥ 3
    | _, _ => x.process op.request.owner = some op.caller)

def Current (s : Workspace.State) (op : KernelOp) :=
  op.applied = Workspace.action s.table op.request

theorem Current.request (h : Current s op) {act : Op} (ap : op.applied = some act) :
    ∃ a, op.request.attempt = some a ∧ a.op = act ∧ a.ok = true := by
  unfold Current Workspace.action at h
  rw [ap] at h
  obtain ⟨a,issued,allowed⟩ := Option.bind_eq_some_iff.mp h.symm
  split at allowed
  · rename_i ok
    exact ⟨a,issued,Option.some.inj allowed,(Bool.and_eq_true _ _ |>.mp ok).1⟩
  · contradiction

theorem editAccess (rep : RepresentsFs m s x) (clock : Clocked s x)
    (cur : Current s op) (who : Issuer x op) :
    EditAccess m x op (Workspace.observe s op.request).edit ∧
    ∀ a pos data, (Workspace.observe s op.request).edit = .patch a pos data →
      (x.inode a).isSome := by
  unfold Workspace.observe
  rw [← show op.applied = _ from cur]
  cases ap : op.applied <;> try exact ⟨True.intro,by intros; contradiction⟩
  rename_i act
  cases act <;> try exact ⟨True.intro,by intros; contradiction⟩
  case openFile fd path flags md =>
    simp only [Workspace.resolve]
    cases look : s.table.lookup path with
    | none =>
      by_cases create : flags.create = true
      · simp only [create,ite_true,Workspace.Event.edit,Bool.or_true,EditAccess]
        refine ⟨?_,by intros; contradiction⟩
        intro u id
        rw [(clock s.clock (Nat.le_refl _)).2] at id
        contradiction
      · simp only [create,Workspace.Event.edit,EditAccess]
        exact ⟨True.intro,by intros; contradiction⟩
    | some i =>
      simp only [Workspace.Event.edit,Bool.or_false]
      split
      · exact ⟨fun u id => ⟨fd,path,flags,md,ap,pathSlot rep look id⟩,by intros; contradiction⟩
      · exact ⟨True.intro,by intros; contradiction⟩
  case write fd data n =>
    have process : x.process op.request.owner = some op.caller := by
      have := who _ ap
      revert this; cases op.request <;> exact id
    cases look : s.table.get op.request.owner fd with
    | none =>
      simp only [Workspace.resolve,look,Workspace.Event.edit,EditAccess]
      exact ⟨True.intro,by intros; contradiction⟩
    | some file =>
      obtain ⟨f,o,u,_,fdOk,id,opened⟩ := descriptor rep process look
      have resolve : Workspace.resolve s op.request.owner (some (.write fd data n)) =
          if file.flags.write then
            some ⟨{file with pos := if file.flags.append then (s.files file.inode).length else file.pos},false⟩
          else none := by rw [Workspace.resolve,look]; rfl
      simp only [resolve]
      by_cases write : file.flags.write = true
      · simp only [write,ite_true,Workspace.Event.edit]
        split
        · exact ⟨True.intro,by intros; contradiction⟩
        · refine ⟨?_,?_⟩
          · intro v idx
            cases Option.some.inj (id.symm.trans idx)
            exact ⟨_,_,_,_,process,fdOk,opened.1⟩
          · intro a pos bytes eq
            cases eq
            rw [id]; rfl
      · simp only [write,Workspace.Event.edit]
        exact ⟨True.intro,by intros; contradiction⟩

inductive Reference (m : Ram) (x : FsNames) (op : KernelOp) (i : Slot) : Prop where
  | inherited (owner : Owner) (p : Fin 16) (f : Fin 32) (o : Fin 128) :
      x.process owner = some p → FileFd m p f o → obj m o = i.val → Reference m x op i
  | selected (fd : Nat) (path : Workspace.Name) (flags : Workspace.Flags) (mode : Nat) :
      op.applied = some (.openFile fd path flags mode) → AtPath m path i → Reference m x op i

def References (m m' : Ram) (x y : FsNames) (op : KernelOp) :=
  ∀ w p, y.process w = some p → ∀ f o, FileFd m' p f o →
    ∀ i : Slot, obj m' o = i.val → inoId m' i < nextId m → Reference m x op i

theorem References.delta (h : References m m' x y op) : FdDelta m m' x y op := by
  rintro i ⟨w,p,f,o,who,fdOk,id⟩
  by_cases old : inoId m' i < nextId m
  · cases h w p who f o fdOk i id old with
    | inherited a b c d owner file inode => exact .inl ⟨a,b,c,d,owner,file,inode⟩
    | selected fd path flags md ap hit => exact .inr (.inl ⟨fd,path,flags,md,ap,hit⟩)
  · exact .inr (.inr (by omega))

end JobChannel.HTTPS.Agent.ToolsShared
