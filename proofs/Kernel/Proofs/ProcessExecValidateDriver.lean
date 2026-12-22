import Kernel.Proofs.ProcessExecValidateSpec
import Kernel.Proofs.ProcessFilesPool

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.ExecValidation
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Direct.ProcessFiles (Before)
open Direct.ProcessFiles.Ordinary (Cost)
open Direct.ProcessFiles.Exec.Validation (Preserves)
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def Protected (p : Addr) : Prop := Framed.Protected p ∨ Direct.FsRun.Metadata p

abbrev Proof := AvoidCert Protected FilePC.Mark

omit [Kernel.Proofs.NetworkConfig] in
theorem metaInput (p : Addr) (h : Direct.FsRun.Metadata p) : Inputs p :=
  Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records (.inl h))

omit [Kernel.Proofs.NetworkConfig] in
theorem protectedGlobal {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x210b10 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x211d60) :
    Avoids Protected (Write.store a v).journal := by
  have old := SlotModel.ProcessRun.ExecPre.ArgvFramed.protectedGlobal (v := v) lo hi
  refine ⟨old.1,?_⟩
  rintro p b mem (prior | md)
  · exact old.2 p b mem prior
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
  unfold Direct.FsRun.Metadata Window at md
  rw [addr_sum _ _ (by omega)] at md
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem protectedConst {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (check : decide (0x629300 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x1a00000) = true)
    (bound : decide (a.toNat + n/8 ≤ 0x1604000 ∧
      (a.toNat + n/8 ≤ 0x62a988 ∨ 0x62aa00 ≤ a.toNat)) = true)
    (clock : decide (a.toNat + n/8 ≤ 0x629968 ∨ 0x629978 ≤ a.toNat) = true) :
    Avoids Protected (Write.store a v).journal := by
  have := of_decide_eq_true check
  have old := Framed.LoaderBoundary.protectedConst (v := v) mac flag
    (decide_eq_true (by omega)) bound clock
  refine ⟨old.1,?_⟩
  rintro p b mem (prior | md)
  · exact old.2 p b mem prior
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
  unfold Direct.FsRun.Metadata Window at md
  rw [addr_sum _ _ (by omega)] at md
  omega

def Tick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Preserves (Step w e sig) k a c o ∧ a.cpu.RIP ≠ 0x200cae

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a : PlatformState} {i : Fin 16} {x : View} {Q : View → Prop}

theorem interrupt {c : PlatformState} {o : StepObs}
    (h : SlotModel.KernelInterruption w e sig k a c o)
    (hw : valid w) (skip : Registry.PC.skip a) (control : RunControl a)
    (other : Before a.cpu.RIP) : Tick w e sig k a c o :=
  ⟨⟨Step.interrupt h hw skip control other.1,
    h.stable.mono (fun p hp => Inputs.stable hw (metaInput p hp)),
    h.stable.mono (fun _ hp => SlotModel.ProcessRun.ExecPre.pool_stable hw hp)⟩,other.2⟩

def StableCursor (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => SlotModel.Ready w e b ∧ SlotModel.KernelState b ∧
    SlotModel.Kept a b ∧ SlotModel.DataKept a b ∧
    ∃ x, Proof n x Q ∧ Matches x (view b) ∧ Frame (Resume.StableByte w) x.ram b.cpu.external

theorem stableNormal :
    Resume.Normal e sig (Tick w e sig) (Resume.Eligible sig) (StableCursor w e a Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,x,proof,mt,stable⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : b.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.1.1.original.stable mt guard
    obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
      SlotModel.ordinary (op := op) h clear (atSite.symm ▸ site.1.1.original) guard'
    have ret : SlotModel.Retirement w e sig k b c o op :=
      ⟨h,seg.segments,clear,atSite.symm ▸ site.1.1.original,guard',tracked,t,issue,svc⟩
    rw [eq] at issue res
    have allStores := safe (reading e sig op k b)
    have log := allStores.mono (T := Framed.Protected) (fun _ hp => .inl hp)
    have md := issueFrame issue h.world svc metaInput (allStores.mono (fun _ hp => .inr hp)).2
    have miss : StoresAvoid Driver.Miss e sig k b := by
      intro q v mem bad
      rw [issue.log] at mem
      exact log.2 q v mem (.inl (.inr bad))
    have fr := issueFrame issue h.world svc History.protectedInput
      (log.mono (fun _ hp => .inl (.inl hp))).2
    have words := issueFrame issue h.world svc Words.input (log.mono (fun _ hp => .inr hp)).2
    have chk : RequestStep w e sig k b c o :=
      ⟨⟨.inr ⟨op,ret⟩,SlotModel.LoaderBoundary.beforeStore issue log.1⟩,
        fr.mono fun _ hp => .inl hp⟩
    have hist : History.Step w e sig k b c o :=
      ⟨chk,fun hit => site.1.1.skip (atSite.symm.trans hit),ret.mxcsrOf site.1.1.mxcsr,
        fr.mono (fun _ hp => .inr hp),⟨fun _ => ret.site.bytes.1,h.masked⟩⟩
    exact ⟨n,c,o,rfl,edge,
      ⟨⟨⟨⟨⟨hist,miss⟩,fun hit => site.1.2 (atSite.symm.trans hit)⟩,words,
        .inr (by rw [issue.log]; exact Framed.protectedRows log)⟩,
        md,Direct.ProcessFiles.dispatchPool h.world (.inr chk.kernel)⟩,
        fun hit => site.2.2 (atSite.symm.trans hit)⟩,
      ⟨post,ret.kernel seg,keep.trans ret.kept,data.trans ret.data,_,cont _,(mt.apply _).trans res,
        History.stableIssue stable issue svc⟩,carry⟩

theorem stablePauses (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (Tick w e sig) (Resume.Eligible sig) (StableCursor w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,x,proof,mt,stable⟩ more go
  have ip : inText b.cpu.RIP ∧ Registry.PC.skip b ∧ Before b.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have eq : b.cpu.RIP = pc := mt.pc.trans hpc
      unfold Registry.PC.skip
      rw [eq]
      exact ⟨site.1.1.original.bytes.1,site.1.1.skip,site.2⟩
  obtain ⟨d,c,o,r,p⟩ := SlotModel.kernelHandler he h seg.segments ip.1 go
  obtain ⟨same,res⟩ := SlotModel.Kept.resume h p.ready p.trip p.mx
  have no : Registry.PC.skip d ∧ Before d.cpu.RIP := by
    unfold Registry.PC.skip
    rw [p.trip.delivery.rip]
    unfold Before
    decide
  have entered : RunControl d := by
    refine ⟨?_,?_⟩
    · intro _
      rw [p.trip.delivery.rip]
      exact ⟨by decide,by decide⟩
    · have eq := SlotModel.stepCpu p.trip.enter (RunNmi.uniform_enter p.prepared).1
      exact (congrArg interruptFlag eq).trans (RunNmi.enter_masked e _)
  exact ⟨_,c,p.trip.detour
    (interrupt (.enter p) h.world ip.2.1 ⟨fun _ => ip.1,h.masked⟩ ip.2.2)
    (interrupt (.leave p) h.world no.1 entered no.2),
    ⟨p.ready,p.kernel seg,keep.trans same,data.trans p.data,x,proof,mt.trans res,
      stable.trans p.trip.restore.frame⟩,p.consumes⟩

theorem followStable (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i a)
    (back : FlowCert.DmaBacked a.cpu.external) (proof : Proof n x Q) (mt : Matches x (view a))
    (stable : Frame (Resume.StableByte w) x.ram a.cpu.external) :
    Cost e sig (Preserves (Step w e sig)) n k a (fun _ c =>
      SlotModel.Selected w e i c ∧ HighCert.Ready w e c ∧ Kept a c ∧ DataKept a c ∧ ∃ y, Q y ∧
        Matches y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external) := by
  have start : StableCursor w e a Q n k a := ⟨sel.ready,sel.kernel,.refl _,.refl _,x,proof,mt,stable⟩
  have plan : Resume.PlanCost e sig (Tick w e sig) n k a (fun _ c =>
      Ready w e c ∧ KernelState c ∧ Kept a c ∧ DataKept a c ∧ ∃ y, Q y ∧
        Matches y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external) := by
    refine .segment (Inv := StableCursor w e a Q) (G := Resume.Eligible sig)
      (Next := fun n m => n = m+1) (Done := fun n => n = 0) start stableNormal (stablePauses he)
      id (fun step => step) (fun done => done) ?_
    rintro _ _ _ rfl ⟨post,sc,kept,data,y,fin,my,fr⟩
    cases fin with
    | done out => exact ⟨post,sc,kept,data,y,out,my,fr⟩
  apply plan.history.weaken
  rintro _ c ⟨path,_,post,sc,kept,data,out⟩
  have history := Step.path (path.map fun _ _ _ _ _ hit => hit.1.1)
  have steps := History.Step.path history
  have image := post.image sel.image (RequestStep.tables steps)
  have mem := KernelChecked.memory (RequestStep.path steps) sel.ready post kept sel.memory
  exact ⟨⟨post,sc,sel.system.transfer kept.regs,image,kept.root.trans sel.root,mem,
    by rw [data.debugctl]; exact sel.off⟩,.ofImage post image (History.Step.dmaBacked history back),kept,data,out⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.ExecValidation
