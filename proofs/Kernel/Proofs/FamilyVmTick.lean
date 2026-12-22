import Kernel.Proofs.FamilyVmRun
import Kernel.Proofs.FamilyVmJournal
import Kernel.Proofs.RegistryPCJournalPlan
import Kernel.Proofs.PrepCleanupReload

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
open Kernel.Proofs.Direct.UserMap (current ReloadEvent ReloadChecked reload_issue reload_installed
  reload_write)
open Kernel.Proofs.Direct.UserMap.CheckedUnmap (Step)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k : Nat}
  {model a b c : PlatformState} {o : StepObs} {x : View} {s : Fin 16} {n m : Nat}
  {P Q : View → Prop} {st ret : Addr}

structure VmLog (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  step : Step w e sig model k a c o
  safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) a))
  roles : Frame Registry.roleBytes a.cpu.external c.cpu.external
  files : Frame Registry.fileBytes a.cpu.external c.cpu.external
  mxcsr : c.cpu.MXCSR = a.cpu.MXCSR
  skip : Registry.PC.skip a

theorem VmLog.ofLogged (h : Registry.PC.Journal.Logged w e sig k a c o) (no : Registry.PC.skip a) :
    VmLog w e sig model k a c o :=
  ⟨Step.ofControlled ⟨h.kernel,h.control⟩,h.safe,h.roles,h.files,h.mxcsr,no⟩

theorem VmLog.ofJournal (h : Registry.PC.Journal.Step w e sig k a c o) : VmLog w e sig model k a c o :=
  .ofLogged h.1 h.2

structure JRun (s : Fin 16) (n : Nat) (x : View) (Q : View → Prop) : Prop where
  run : ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
    {model b : PlatformState},
    KernelHandler w e sig → SlotModel.Ready w e b → KernelState b → Matches x (view b) →
    b.cpu.CR3 = c6iMetalLayout.slotPml4 s →
    Resume.PlanCost e sig (VmLog w e sig model) n i b
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        ∃ y, Q y ∧ Matches y (view c))

theorem JRun.cert (s : Fin 16) (p : Registry.PC.Journal.Cert n x P) : JRun s n x P := by
  constructor
  intro w e sig i model b handler ready state mt _
  refine ((Registry.PC.Journal.follow (i := i) handler ready state p mt).map
    fun _ _ _ _ _ h => VmLog.ofJournal h).weaken ?_
  rintro _ c ⟨hc,sc,kc,dc,_,y,q,mc⟩
  exact ⟨hc,sc,kc,dc,y,q,mc⟩

theorem JRun.bind (p : JRun s n x P) (next : ∀ y, P y → JRun s m y Q) :
    JRun s (n+m) x Q := by
  constructor
  intro w e sig i model b handler ready state mt root
  refine (p.run (i := i) (model := model) handler ready state mt root).bind ?_
  rintro k a ⟨ha,sa,ka,da,y,h,ma⟩
  refine ((next y h).run (i := k) (model := model) handler ha sa ma (ka.root.trans root)).weaken ?_
  rintro _ c ⟨hc,sc,kc,dc,z,q,mc⟩
  exact ⟨hc,sc,ka.trans kc,da.trans dc,z,q,mc⟩

theorem JRun.weaken (p : JRun s n x P) (f : ∀ y, P y → Q y) : JRun s n x Q :=
  p.bind (m := 0) fun y h => .cert s (.done (f y h))

omit [Kernel.Proofs.NetworkConfig] in
theorem reloadSkip (pc : a.cpu.RIP = 0x2074ec) : Registry.PC.skip a := by
  unfold Registry.PC.skip
  rw [pc]
  decide

theorem reloadOnceJ (handler : KernelHandler w e sig) (ready : SlotModel.Ready w e b)
    (state : KernelState b) (mt : Matches x (view b)) (pc : x.pc = 0x2074ec)
    (arg : x.regs[7] = c6iMetalLayout.slotPml4 s) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    Resume.PlanCost e sig (VmLog w e sig model) 1 i b
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        Matches {x with pc := 0x2074ef} (view c)) := by
  have ip : b.cpu.RIP = 0x2074ec := mt.pc.trans pc
  have text : inText b.cpu.RIP := ip.symm ▸ Kernel.Proofs.Direct.Schedule.encoded_cr3.1
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => SlotModel.Ready w e a ∧ KernelState a ∧ Kept b a ∧ DataKept b a ∧
      Matches (view b) (view a))
    ⟨ready,state,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a _ _ ⟨ha,sa,kept,data,ma⟩ blocked
    have raised := ha.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    let z := raiseSignal (sig k) a
    have hz : SlotModel.Ready w e z := ha.raise _
    have matchZ : Matches x (view z) := by
      unfold z
      rw [view_raise]
      exact mt.trans ma
    have ipZ : z.cpu.RIP = 0x2074ec := matchZ.pc.trans pc
    have argZ : z.cpu.GPR[7] = c6iMetalLayout.slotPml4 s := (congrArg (·[7]) matchZ.regs).trans arg
    have rootZ := (SlotModel.Kept.raise a (sig k)).root.trans (kept.root.trans root)
    have issue := reload_issue hz clear ipZ argZ rootZ
    have replay : BootPair.ModelReplay w e sig k a :=
      BootPair.ModelReplay.switchRoot (i := some s) hz.world
        ⟨hz.cpuInput clear,ipZ,hz.vmx,argZ,reload_installed hz rootZ⟩
    obtain ⟨c,o,edge,tracked,_,res,carry,svc⟩ :=
      SlotModel.retire (sig := sig) (i := k) ha.toBoundary issue hz.core.rpl hz.core.priv
    have hc := issue.ready hz svc
    have eq := issue.fixed svc
    have keep := (SlotModel.Kept.raise a (sig k)).trans
      (SlotModel.Kept.ofFixed eq (issue.tables hz.world svc))
    have dc := (SlotModel.DataKept.raise a (sig k)).trans (SlotModel.DataKept.fixed eq)
    have check : ReloadChecked w e sig k a c o :=
      ⟨tracked,⟨ha.core.priv,hc.core.priv⟩,keep.root,.realizes issue.uniform.1 issue.raw,replay⟩
    have matchA := mt.trans ma
    have pcA : a.cpu.RIP = 0x2074ec := matchA.pc.trans pc
    have argA : a.cpu.GPR[7] = c6iMetalLayout.slotPml4 s := (congrArg (·[7]) matchA.regs).trans arg
    have wr := reload_write ha pcA argA (kept.root.trans root) clear edge check
    have fr : Frame Registry.PC.Journal.kept a.cpu.external c.cpu.external :=
      wr.frame.mono fun _ hp => SlotModel.Trap.Inputs.stable ha.world (.inl (Registry.PC.Journal.kept_input hp))
    have step : VmLog w e sig model k a c o :=
      ⟨UserMap.CheckedUnmap.write ha pcA argA (kept.root.trans root) clear edge check,
        by rw [wr.log]; exact NicExec.SafeJournal.nil,
        fr.mono fun _ hp => .inl hp,fr.mono fun _ hp => .inr hp,wr.mxcsr,reloadSkip pcA⟩
    refine ⟨c,o,edge,step,⟨hc,(sa.raise _).fixed eq,kept.trans keep,
      data.trans dc,res.pc,res.regs.trans matchZ.regs,res.flags.trans matchZ.flags,?_⟩,carry⟩
    exact (mt.mem.trans ma.mem).trans res.mem
  · rintro k a _ _ ⟨ha,sa,kept,data,ma⟩ go
    have same : a.cpu.RIP = b.cpu.RIP := ma.pc
    have ipA : inText a.cpu.RIP := same.symm ▸ text
    have no : Registry.PC.skip a := reloadSkip (same.trans ip)
    obtain ⟨d,c,o,r,p⟩ := handler ha sa.segments ipA go
    obtain ⟨keep,res⟩ := Kept.resume ha p.ready p.trip p.mx
    have enter := Registry.PC.Journal.pause (.enter p) ⟨fun _ => ipA,ha.masked⟩
    have leave := Registry.PC.Journal.pause (.leave p) (Registry.PC.Journal.entered p)
    have det := Registry.PC.detour p.trip no enter leave
    exact ⟨_,c,det.map fun _ _ _ _ _ h => VmLog.ofLogged h.1 h.2,
      ⟨p.ready,p.kernel sa,kept.trans keep,data.trans p.data,ma.trans res⟩,p.consumes⟩

theorem reloadRunJ (pc : x.pc = 0x2074ec) (arg : x.regs[7] = c6iMetalLayout.slotPml4 s)
    (sp : Inside Inputs x.regs[4] 8) (rd : memLoad x.ram x.regs[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    JRun s 2 x (Kernel.Proofs.Direct.Schedule.Back x ret) := by
  have first : JRun s 1 x (fun y => y = {x with pc := 0x2074ef}) := by
    constructor
    intro w e sig i model b handler ready state mt root
    refine (reloadOnceJ (i := i) (model := model) handler ready state mt pc arg root).weaken ?_
    rintro _ c ⟨hc,sc,kc,dc,mc⟩
    exact ⟨hc,sc,kc,dc,_,rfl,mc⟩
  refine first.bind (m := 1) fun y hy => ?_
  subst hy
  exact (JRun.cert s (Registry.PC.Journal.Checked.Schedule.ret_block
    (x := {x with pc := 0x2074ef})
    (Registry.PC.Mx.mark _ _ Kernel.Proofs.Direct.Schedule.ip2074ef rfl Registry.PC.Mx.unchanged) rfl sp rd low)).weaken
    fun _ post => ⟨post.pc,post.sp,post.keep,post.ram⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
