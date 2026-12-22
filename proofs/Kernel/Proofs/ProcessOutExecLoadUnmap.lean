import Kernel.Proofs.ProcessOutExecLeaf

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.OutExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
open Kernel.Proofs.Direct.UserMap (ReloadEvent ReloadChecked ReloadWrite reload_issue reload_installed
  reload_write)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen PassiveBytes PassiveEffects PassiveSite
  VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k : Nat}
  {model a b c : PlatformState} {o : StepObs} {x : View} {s : Fin 16} {n m : Nat}
  {P Q : View → Prop} {ret : Addr}

open Kernel.Proofs.Direct.ProcessOutside.Exec (BeforeMeta)

theorem preloadOnce (handler : KernelHandler w e sig) (ready : SlotModel.Ready w e b)
    (state : KernelState b) (mt : Matches x (view b)) (pc : x.pc = 0x2074ec)
    (arg : x.regs[7] = c6iMetalLayout.slotPml4 s) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    Resume.PlanCost e sig (BeforeMeta (PLogR w e sig)) 1 i b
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
    refine ⟨c,o,edge,⟨⟨.inr ⟨wr,edge⟩,wr.frame.mono fun _ hp =>
      Direct.Inputs.stable ha.world (Direct.PrepCopy.Pipe.metaInput hp)⟩,by rw [pcA]; decide⟩,
      ⟨hc,(sa.raise _).fixed eq,kept.trans keep,
      data.trans dc,res.pc,res.regs.trans matchZ.regs,res.flags.trans matchZ.flags,?_⟩,carry⟩
    exact (mt.mem.trans ma.mem).trans res.mem
  · rintro k a _ _ ⟨ha,sa,kept,data,ma⟩ go
    have same : a.cpu.RIP = b.cpu.RIP := ma.pc
    have ipA : inText a.cpu.RIP := same.symm ▸ text
    have no : Registry.PC.skip a := reloadSkip (same.trans ip)
    have other : ProcessFiles.Before a.cpu.RIP := by
      unfold ProcessFiles.Before
      rw [same,ip]
      decide
    obtain ⟨d,c,o,r,p⟩ := handler ha sa.segments ipA go
    obtain ⟨keep,res⟩ := Kept.resume ha p.ready p.trip p.mx
    have leave : Registry.PC.skip d ∧ ProcessFiles.Before d.cpu.RIP := by
      unfold Registry.PC.skip ProcessFiles.Before
      rw [p.trip.delivery.rip]
      decide
    have inp : ∀ q, Widen Registry.PC.Journal.kept q → Inputs q :=
      NetRun.DenialVisit.Widen.input fun _ => Registry.PC.Journal.kept_input
    have det := p.trip.detour (P := BeforeMeta (PLogR w e sig))
      ⟨⟨.inl ⟨⟨Registry.PC.Avoid.pause inp (.enter p) ⟨fun _ => ipA,ha.masked⟩,no⟩,other.1⟩,
        (KernelInterruption.enter p).stable.mono fun _ hp =>
          Direct.Inputs.stable ha.world (Direct.PrepCopy.Pipe.metaInput hp)⟩,other.2⟩
      ⟨⟨.inl ⟨⟨Registry.PC.Avoid.pause inp (.leave p) (Registry.PC.Journal.entered p),leave.1⟩,
        leave.2.1⟩,(KernelInterruption.leave p).stable.mono fun _ hp =>
          Direct.Inputs.stable ha.world (Direct.PrepCopy.Pipe.metaInput hp)⟩,leave.2.2⟩
    exact ⟨_,c,det,
      ⟨p.ready,p.kernel sa,kept.trans keep,data.trans p.data,ma.trans res⟩,p.consumes⟩

structure ImageRun (s : Fin 16) (n : Nat) (x : View) (Q : View → Prop) : Prop where
  run : ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {b : PlatformState},
    KernelHandler w e sig → SlotModel.Ready w e b → KernelState b → Matches x (view b) →
    b.cpu.CR3 = c6iMetalLayout.slotPml4 s →
    Resume.PlanCost e sig (BeforeMeta (PLogR w e sig)) n i b
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        ∃ y, Q y ∧ Matches y (view c))

theorem ImageRun.cert (s : Fin 16) (p : ProcessOutside.Exec.Leaf.Cert n x Q) :
    ImageRun s n x Q := by
  constructor
  intro w e sig i b handler ready state mt _
  have run := ProcessOutside.Exec.Leaf.follow (i := i) handler ready state p mt
  apply (Resume.PlanCost.map run (Q := BeforeMeta (PLogR w e sig)) fun _ _ _ _ _ h =>
    ⟨⟨.inl h.1.1,h.1.2⟩,h.2⟩).weaken
  rintro _ c ⟨hc,sc,kc,dc,_,y,q,mc⟩
  exact ⟨hc,sc,kc,dc,y,q,mc⟩

theorem ImageRun.bind (p : ImageRun s n x P) (next : ∀ y, P y → ImageRun s m y Q) : ImageRun s (n+m) x Q := by
  constructor
  intro w e sig i b handler ready state mt root
  refine (p.run (i := i) handler ready state mt root).bind ?_
  rintro k a ⟨ha,sa,ka,da,y,h,ma⟩
  refine ((next y h).run (i := k) handler ha sa ma (ka.root.trans root)).weaken ?_
  rintro _ c ⟨hc,sc,kc,dc,z,q,mc⟩
  exact ⟨hc,sc,ka.trans kc,da.trans dc,z,q,mc⟩

theorem ImageRun.weaken (p : ImageRun s n x P) (f : ∀ y, P y → Q y) : ImageRun s n x Q :=
  p.bind (m := 0) fun y h => .cert s (.done (f y h))

theorem preload (pc : x.pc = 0x2074ec) (arg : x.regs[7] = c6iMetalLayout.slotPml4 s)
    (sp : Inside Inputs x.regs[4] 8) (rd : memLoad x.ram x.regs[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    ImageRun s 2 x (Kernel.Proofs.Direct.Schedule.Back x ret) := by
  have first : ImageRun s 1 x (fun y => y = {x with pc := 0x2074ef}) := by
    constructor
    intro w e sig i b handler ready state mt root
    refine (preloadOnce (i := i) handler ready state mt pc arg root).weaken ?_
    rintro _ c ⟨hc,sc,kc,dc,mc⟩
    exact ⟨hc,sc,kc,dc,_,rfl,mc⟩
  refine first.bind (m := 1) fun y hy => ?_
  subst hy
  exact (ImageRun.cert s (ProcessOutside.Exec.Leaf.unmap (Kernel.Proofs.ProcessOutExecUnmap.Kernel.Proofs.Registry.PC.UnmapJournal.Checked.Schedule.ret_block
    (x := {x with pc := 0x2074ef})
    (ProcessFiles.Ordinary.markOther _ _ Kernel.Proofs.Direct.Schedule.ip2074ef rfl
      Registry.PC.Mx.unchanged rfl) rfl sp rd low))).weaken
    fun _ post => ⟨post.pc,post.sp,post.keep,post.ram⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.OutExec

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.OutExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.UserAlloc.Vm (PLogR)
open SlotModel.UserAlloc.Vm.OutExec (ImageRun preload)
open Kernel.Proofs.Direct.ProcessOutside.Exec (BeforeMeta)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {x : View} {i : Fin 16} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {b a c : PlatformState} {k j n l : Nat} {ip : Addr}

theorem unmapRun (h : ImageCommitStart i x)
    (layout : Direct.UserMap.LayoutWords x.ram) (tree : Direct.UserState.Tree x.ram i)
    (active : Direct.UserMap.current x.ram i = true)
    (root : memLoad x.ram (Direct.UserMap.cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) :
    ImageRun i 131115 x (Direct.RoleLoader.ElfCall i 0x123fe40 0x201c36 x) := by
  have start : ImageRun i 12 x (Direct.RoleLoader.UnmapCall 0x123fe40 x) :=
    (ImageRun.cert i (Kernel.Proofs.ProcessOutExecLeaves.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecJournal.save h)).bind (m := 5) fun _ p => ImageRun.cert i (Kernel.Proofs.ProcessOutExecLeaves.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecJournal.execUnmapSetup p)
  refine start.bind (m := 131103) fun y call => ?_
  have caller := call.caller Direct.RoleLoader.exec_stack h.arg layout tree (fun _ => root)
  have same : Direct.UserMap.current y.ram i = true :=
    (call.current Direct.RoleLoader.exec_stack i).trans active
  have reset := ProcessOutside.Exec.Leaf.unmap
    (Kernel.Proofs.ProcessOutExecUnmap.Kernel.Proofs.Registry.PC.UnmapJournal.Checked.SlotModel.UserMap.user_unmap_all caller)
  rw [ite_eq_left same] at reset
  refine (ImageRun.cert i reset).bind (m := 6) fun z done => ?_
  have sp := done.sp.trans (ite_eq_left same)
  have area : Inside Inputs z.regs[4] 8 := sp.symm ▸ caller.returnWord
  have rd : memLoad z.ram z.regs[4] 64 = 0x2016ef := sp.symm ▸ done.fetch
  refine (preload (done.pc.trans (ite_eq_left same)) (done.root same) area rd
    caller.target).bind (m := 4) fun r back => ?_
  have rsp : r.regs[4] = 0x123fe40 + 16 := by rw [back.sp,sp]; rfl
  exact (ImageRun.cert i (Kernel.Proofs.ProcessOutExecLeaves.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecJournal.execLoadSetup back.pc rsp)).weaken fun _ load =>
    Direct.RoleLoader.elf_call Direct.RoleLoader.exec_stack h.arg h.ret call done
      (execLoadBack back load)

omit [Kernel.Proofs.NetworkConfig] in
theorem unmapPlan [Kernel.Proofs.NetworkConfig] (v : ExecImageVisit w e sig b k i j a n l c)
    (cut : CommitInput w e sig b k i ip j a) :
    Resume.PlanCost e sig (BeforeMeta (PLogR w e sig)) 131115 l c (ExecUnmapped w e sig b i l c) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have plan := unmapRun v.call v.resources.io.data (v.selected.image.slots i)
    (v.activeFrom cut) (v.rootFrom cut)
  refine (plan.run (i := l) (sig := sig) (kernelHandler here.boot.2.1)
    v.selected.ready v.selected.kernel (.refl _) v.selected.root).history.weaken ?_
  rintro _ _ ⟨path,elapsed,rd,sd,kd,dd,call⟩
  exact ⟨path.map fun _ _ _ _ _ h => PLogR.vm (model := b) h.1.1,elapsed,rd,sd,kd,dd,call⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.OutExec
