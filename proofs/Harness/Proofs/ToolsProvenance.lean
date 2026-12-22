import Harness.Spec.Tools.WorkspaceRefinement
import Harness.Proofs.ToolsFrame
import Harness.Proofs.CommandIngressOrigins
import Harness.Spec.Channel.Harness.Workspace.Refinement

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent
open X86.Machine Kernel.Spec.Platform Kernel.Spec.Layout Harness.Spec.Runtime _root_.JobChannel.Harness KernelRamfs
open _root_.JobChannel.Harness.Workspace (Scenario Initial Inode Op Request commandIndex Justified Attribution)
open Pipes (sent taken Frames)
open Disclosure hiding sent

variable {m : Ram} {r : KernelRun} {k l n fuel stop : Nat} {op : KernelOp}
  {init : Initial} {scenario : Scenario} {ops : List KernelOp} {reqs : List Request}
  {s : Service} {server : ProviderLog}

theorem secretHostKey_isolated (inv : RamfsConcreteInv m)
    {user want : Nat} (tools : user = UID_TOOLS) (positive : 0 < want) :
    perm m INO_HOST_KEY user want = false := by
  rw [perm, tools, inv.key.2.2.1, inv.key.2.2.2]
  change ((0 : Nat) &&& want == want) = false
  simp [Ne.symm (Nat.ne_of_gt positive)]

theorem hostKey_denied (inv : RamfsConcreteInv m) {user : Nat} (tools : user = UID_TOOLS)
    {path : Workspace.Name} (hit : AtPath m path INO_HOST_KEY)
    (fd md : Nat) (f : Workspace.Flags) (other : Workspace.Name) (args : List Bytes) :
    ¬ Checked m user (.openFile fd path f md) ∧
    ¬ Checked m user (.chmod path md) ∧ ¬ Checked m user (.unlink path) ∧
    ¬ Checked m user (.rename path other) ∧ ¬ Checked m user (.rename other path) ∧
    ¬ Checked m user (.exec path args) := by
  have denied : ¬ MayMove m user path := by
    intro h
    have grant := h INO_HOST_KEY INO_SECRET hit inv.key.1.2.2.2.1
    rw [perm, tools, inv.secret.2.2.1, inv.secret.2.2.2] at grant
    change false = true at grant
    contradiction
  refine ⟨?_,?_,denied,fun h => denied h.1,fun h => denied h.2,?_⟩
  · rintro ⟨positive,ok⟩
    have yes := ok _ hit
    rw [secretHostKey_isolated inv tools positive] at yes
    contradiction
  · intro h
    have yes := h _ hit
    rw [inv.key.2.2.1,tools] at yes
    contradiction
  · intro h
    have yes := h _ hit
    rw [secretHostKey_isolated inv tools (by decide : 0 < 1)] at yes
    contradiction

private theorem noKeyOpen {x y : FsNames} {st : Workspace.State}
    (inv : RamfsConcreteInv (fsRam r k)) (tr : KernelOpTransition r k l op st x y) :
    ¬ ExistingOpen (fsRam r k) op INO_HOST_KEY := by
  rintro ⟨fd,path,f,md,applied,hit⟩
  exact (hostKey_denied inv rfl hit fd md f [] []).1 (tr.checked _ applied)

private theorem noKeyRead {x y : FsNames} {st : Workspace.State}
    (inv : RamfsConcreteInv (fsRam r k)) (tr : KernelOpTransition r k l op st x y)
    (prior : ¬ Held (fsRam r k) x INO_HOST_KEY) :
    op.source ≠ some INO_HOST_KEY := by
  intro src
  have copy := tr.copy
  split at copy
  · rename_i rd _
    obtain ⟨i,eq,_,how⟩ := copy
    cases Option.some.inj (eq.symm.trans src)
    split at how
    · obtain ⟨_,⟨fd,o,_,who,found,_,obj,_⟩,_⟩ := how
      exact prior ⟨_,_,fd,o,who,found,obj⟩
    · obtain ⟨path,args,applied,hit,_⟩ := how
      exact (hostKey_denied inv rfl hit 0 0 {} [] args).2.2.2.2.2 (tr.checked _ applied)
  · rw [src] at copy
    contradiction

private theorem keyStep {x y : FsNames} {st : Workspace.State}
    (rep : RepresentsFs (fsRam r k) st x) (tr : KernelOpTransition r k l op st x y)
    (prior : ¬ Held (fsRam r k) x INO_HOST_KEY) :
    (¬ Held (fsRam r l) y INO_HOST_KEY) ∧
    contents (fsRam r l) INO_HOST_KEY = contents (fsRam r k) INO_HOST_KEY := by
  have no := noKeyOpen rep.inv tr
  constructor
  · intro new
    rcases tr.handles _ new with old | granted | fresh
    · exact prior old
    · exact no granted
    · have lt := (rep.inv.live INO_HOST_KEY rep.inv.key.1.2.1).1
      rw [rep.inv.key.2.1] at lt
      rw [tr.inv.key.2.1] at fresh
      exact Nat.not_le_of_gt lt fresh
  · rw [(tr.refines rep).1.bytes _ _ tr.table.keyId,rep.bytes _ _ rep.table.keyId]
    change Workspace.applyEdit st.files (Workspace.observe st op.request).edit (.initial 3) = _
    have access := tr.access
    cases edit : (Workspace.observe st op.request).edit with
    | keep => rfl
    | clear a =>
      rw [edit] at access
      have ne : Inode.initial 3 ≠ a := by
        intro eq
        subst a
        exact no (access _ rep.table.keyId)
      simp [Workspace.applyEdit,Workspace.put,ne]
    | patch a pos data =>
      rw [edit] at access
      have ne : Inode.initial 3 ≠ a := by
        intro eq
        subst a
        exact prior (access _ rep.table.keyId)
      simp [Workspace.applyEdit,Workspace.put,ne]

theorem KernelTraceRefines.hostKey (tr : KernelTraceRefines r k l init reqs ops) :
    (∀ pre, pre <+: ops → contents (fsRam r (checkpoint k pre)) INO_HOST_KEY =
      contents (fsRam r k) INO_HOST_KEY) ∧
    (∀ a ∈ ops, a.source ≠ some INO_HOST_KEY) ∧
    contents (fsRam r l) INO_HOST_KEY = contents (fsRam r k) INO_HOST_KEY := by
  obtain ⟨names,b,steps,_,_,_,stable⟩ := tr.cert
  have invariant : ∀ pre, pre <+: ops →
      (¬ Held (fsRam r (checkpoint k pre)) (names (checkpoint k pre)) INO_HOST_KEY) ∧
      contents (fsRam r (checkpoint k pre)) INO_HOST_KEY = contents (fsRam r k) INO_HOST_KEY := by
    intro pre sub
    refine kernelInduction (P := fun z =>
      (¬ Held (fsRam r (checkpoint k z)) (names (checkpoint k z)) INO_HOST_KEY) ∧
      contents (fsRam r (checkpoint k z)) INO_HOST_KEY = contents (fsRam r k) INO_HOST_KEY)
      ⟨?_,rfl⟩ ?_ sub
    · rintro ⟨w,p,fd,o,who,found,_⟩
      obtain ⟨d,desc⟩ := b.table.covered _ _ who _ _ found
      have bad := (b.table.slots _ _ who fd.val d).mpr ⟨fd,o,rfl,desc,found⟩
      contradiction
    · intro left a right part ih
      have rep := kernelPrefixes b steps (show left <+: ops from ⟨_,part.symm⟩)
      obtain ⟨safe,eq⟩ := keyStep rep (steps _ _ _ part) ih.1
      rw [checkpoint_snoc]
      exact ⟨safe,eq.trans ih.2⟩
  refine ⟨fun pre sub => (invariant pre sub).2,?_,
    (stable _).trans (invariant ops List.prefix_rfl).2⟩
  intro a mem
  obtain ⟨pre,post,part⟩ := List.append_of_mem mem
  have sub : pre <+: ops := ⟨_,part.symm⟩
  exact noKeyRead (kernelPrefixes b steps sub).inv (steps _ _ _ part) (invariant pre sub).1

private theorem plannedValid (r : KernelRun) (k n : Nat) (s : Service) :
    ∀ f ∈ plannedTools r k n s, f.ok .command := by
  intro f h
  obtain ⟨o,hm,fromOutput⟩ := List.mem_filterMap.mp h
  split at fromOutput
  · rename_i he
    cases fromOutput
    rw [← he]
    exact (core_guarantees _ _ _).2.2 _ hm
  · contradiction

theorem kernelToolEffects_refined (flow : Follows r k n s) (verified : Core.assurance r k n s)
    (auth : Authenticated s.receipts server)
    (tr : KernelTraceRefines r k (k+n) init
      (Workspace.cut scenario (commandsAt r k n fuel) stop) ops) :
    KernelToolEffects r k n s server init scenario fuel stop ops := by
  have origin := toolOrigins flow verified auth init scenario fuel stop
  have cert : Assurance s.settings s.receipts (s.book n)
      (sent r k n .reply) (sent r k n .result) (taken r k n .command) := verified
  have eq : fsEvents init ops = Workspace.trace init scenario (commandsAt r k n fuel) stop := by
    rw [fsEvents,tr.driven,Workspace.trace]
  have raw := Workspace.wire_refinement init scenario (plannedTools r k n s)
    (plannedValid r k n s) _ cert.commandBytes fuel stop
  have ref := Workspace.prefix_refinement (s := scenario) init
    (List.prefix_refl (commandsAt r k n fuel)) stop
  have sim := tr.simulates
  refine ⟨origin,eq.symm ▸ raw,eq.symm ▸ ref,sim.1,?_,?_,?_,?_,tr.hostKey.2⟩
  · rw [replayFs,tr.driven]
    exact sim.2
  · intro a mem
    have hm := List.mem_map_of_mem (f := KernelOp.request) mem
    rw [tr.driven] at hm
    exact (Workspace.prefix_origin (s := scenario)
      (List.prefix_refl (commandsAt r k n fuel)) stop).2 _ hm
  · intro pre a post action part ok
    obtain ⟨⟨tail,split⟩,act,_⟩ := tr.event part
    let e := Workspace.observe (replayFs init pre) a.request
    have actual : e.op = some action := act.symm.trans ok
    have why := ref.effects _ _ _ _ split actual
    have mem : e ∈ Workspace.trace init scenario (commandsAt r k n fuel) stop := by
      rw [Workspace.trace,split]
      exact List.mem_append_right _ List.mem_cons_self
    refine ⟨why,?_⟩
    change ProviderOrSetup r k n fuel s server e.request
    have eligible := ref.applied e mem action actual
    have tagged : commandIndex e.request = none → ∃ i x, e.request = .setup i x := by
      cases q : e.request <;> rw [q] at eligible <;> simp [commandIndex,Request.attempt] at *
    cases idx : commandIndex e.request with
    | none => exact .inl (tagged idx)
    | some i =>
      obtain ⟨c,a,rest⟩ := origin.indexed _ mem _ idx
      exact .inr ⟨i,c,a,idx,rest⟩
  · intro pre a post data part read
    obtain ⟨⟨tail,split⟩,_,actual⟩ := tr.event part
    obtain ⟨rd,got,bytes⟩ := Option.map_eq_some_iff.mp (actual.symm.trans read)
    refine ⟨rd,got,bytes,?_,?_⟩
    · have bound := ref.binding _ _ _ _ split got
      rw [fsEvents,Workspace.requests] at bound
      exact bound
    · intro j b found
      rw [← bytes] at found
      exact Workspace.byte_origin init (List.prefix_refl (commandsAt r k n fuel))
        stop split got j b found

theorem kernelRead_origin (flow : Follows r k n s) (verified : Core.assurance r k n s)
    (auth : Authenticated s.receipts server)
    (tr : KernelTraceRefines r k (k+n) init
      (Workspace.cut scenario (commandsAt r k n fuel) stop) ops)
    {j : Nat} {p : Fin 16} (lo : k ≤ j) (hi : j < k+n) (entry : WorkspaceEntry r j p)
    (read : (r.state j).cpu.GPR[0].toNat = 0) :
    ∃ pre a post, ops = pre ++ a :: post ∧ a.entry = j ∧ a.caller = p ∧
      j < a.finish ∧ (r.state a.finish).cpu.CPL = 3 ∧
      (r.state a.finish).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
      (∀ u, j < u → u < a.finish → (r.state u).cpu.CPL = 3 →
        (r.state u).cpu.CR3 ≠ c6iMetalLayout.slotPml4 p) ∧
      ((r.state a.finish).cpu.GPR[0].toNat < 2^63 →
        ∃ rd i call, Workspace.commandIndex a.request = some i ∧
          CameFrom r k n s server i call ∧
          (commandsAt r k n fuel)[i]? = some call.frame ∧
          (Workspace.observe (replayFs init pre) a.request).read? = some rd ∧
          rd.via = .descriptor (r.state j).cpu.GPR[7].toNat ∧
          rd.want = min (r.state j).cpu.GPR[2].toNat chunkMax ∧
          rd.data = a.readBuffer r ∧
          ∀ u < (r.state a.finish).cpu.GPR[0].toNat,
            Attribution init scenario (commandsAt r k n fuel) (fsEvents init pre)
              rd.file.inode (rd.file.pos+u)
              (ramReadByte (fsRam r a.finish) (userByte p (r.state j).cpu.GPR[6] u))) := by
  have eff := kernelToolEffects_refined flow verified auth tr
  obtain ⟨pre,a,post,t,part,ej,cp,attempt,num,args,ret,active⟩ := tr.syscall lo hi entry
  have kind : ∃ fd want, t.op = .read fd want := by
    rw [read] at num
    cases h : t.op <;> rw [h] at num <;> try contradiction
    exact ⟨_,_,rfl⟩
  obtain ⟨fd,want,hread⟩ := kind
  obtain ⟨_,_,steps,_⟩ := tr.cert
  obtain ⟨lt,_,_,_,_,_,cpl,root,_,_,first⟩ := (steps _ _ _ part).issued t attempt
  subst j p
  refine ⟨pre,a,post,part,rfl,rfl,lt,cpl,root,first,?_⟩
  intro success
  have ok : t.ok = true := by
    unfold ResultAt at ret
    split at ret
    · assumption
    · exact (Nat.not_le_of_gt success ret).elim
  have applied := (active ok).trans (congrArg some hread)
  obtain ⟨why,origin⟩ := eff.applied _ _ _ _ part applied
  obtain ⟨out,rd,got,via,limit,bytes⟩ := tr.readBuffer part applied
  obtain ⟨rd',got',_,_,attr⟩ := eff.returned _ _ _ _ part out
  cases Option.some.inj (got'.symm.trans got)
  rw [hread] at args
  obtain ⟨fdEq,wantEq⟩ := args
  rcases origin with ⟨i,x,setup⟩ | ⟨i,call,_,index,source,frame,_⟩
  · rw [setup] at why
    simp [Justified,Workspace.Setup,Workspace.Replacement,Workspace.WriteArg] at why
  · rw [fdEq,wantEq]
    refine ⟨_,i,call,index,source,frame,got,via,limit,bytes,?_⟩
    intro u hu
    apply attr
    rw [KernelOp.readBuffer,List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hu)]
    simp only [List.getElem_ofFn,KernelOp.buffer]

end JobChannel.HTTPS.Agent
