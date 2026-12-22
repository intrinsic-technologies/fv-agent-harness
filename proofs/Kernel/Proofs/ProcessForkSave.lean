import Kernel.Proofs.FamilyForkSaveRx
import Kernel.Proofs.ProcessFilesOther

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open FxState
open ProcessFiles (Before WithBefore)
open ProcessFiles.Ordinary (Cost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k j : Nat}
  {a b c : PlatformState} {p : Fin 16} {x : View} {pc ret : Addr} {o : StepObs}

private abbrev BeforeCost (e : PlatformEnv) (sig : SignalSchedule) (P : Check) :=
  Resume.PlanCost e sig (WithBefore P)

private theorem afterPausesF {P : Check} {R : Resume.Post} (handler : SlotModel.KernelHandler w e sig)
    (h : SlotModel.Ready w e b) (seg : SlotModel.KernelState b) (text : inText b.cpu.RIP)
    (no : Registry.PC.skip b) (rx : Before b.cpu.RIP)
    (head : b.cpu.RIP ≠ 0x20265b)
    (check : ∀ k a c o, Edge e sig k a c o → SlotModel.KernelInterruption w e sig k a c o →
      Registry.PC.skip a → P k a c o)
    (step : ∀ {k a}, i ≤ k → Span e sig (SlotModel.KernelInterruption w e sig) i b k a →
      SlotModel.Ready w e a → SlotModel.KernelState a → SlotModel.Kept b a →
      SlotModel.DataKept b a → Direct.Matches (view b) (view a) →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig k) a) →
      ∃ c o, Edge e sig k a c o ∧ P k a c o ∧ R (k+1) c ∧ Resume.Carries sig k a c) :
    BeforeCost e sig (Ctl (Rx P)) 1 i b R := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Span e sig (SlotModel.KernelInterruption w e sig) i b k a ∧
        SlotModel.Ready w e a ∧ SlotModel.KernelState a ∧ SlotModel.Kept b a ∧
        SlotModel.DataKept b a ∧ Direct.Matches (view b) (view a) ∧
        Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨.zero _ _,h,seg,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a le _ ⟨path,ha,sa,kept,data,mt,hf⟩ blocked
    have raised := ha.raise (sig k)
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    obtain ⟨c,o,edge,chk,post,carry⟩ :=
      step le path ha sa kept data mt hf (fun q => blocked ⟨q,raised.free,raised.run.movss⟩)
    exact ⟨c,o,edge,⟨⟨⟨chk,(fun eq => rx.1 (ip.symm.trans eq)),
        fun eq => head (ip.symm.trans eq)⟩,fun _ => ip.symm ▸ text,ha.masked⟩,ip.symm ▸ rx⟩,
      post,carry⟩
  · rintro k a _ _ ⟨path,ha,sa,kept,data,mt,hf⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    obtain ⟨d,c,o,r,q⟩ := handler ha sa.segments (ip.symm ▸ text) go
    obtain ⟨keep,res⟩ := SlotModel.Kept.resume ha q.ready q.trip q.mx
    have leave : Registry.PC.skip d := by
      unfold Registry.PC.skip
      rw [q.trip.delivery.rip]
      decide
    have away : Before d.cpu.RIP := by
      unfold Before
      rw [q.trip.delivery.rip]
      decide
    exact ⟨_,c,q.trip.detour
        ⟨⟨⟨check _ _ _ _ q.trip.enter (.enter q) (fun eq => no (ip.symm.trans eq)),
          (fun eq => rx.1 (ip.symm.trans eq)),fun eq => head (ip.symm.trans eq)⟩,
          fun _ => ip.symm ▸ text,ha.masked⟩,ip.symm ▸ rx⟩
        ⟨⟨⟨check _ _ _ _ q.trip.leave (.leave q) leave,away.1,
          by rw [q.trip.delivery.rip]; decide⟩,Registry.PC.Journal.entered q⟩,away⟩,
      ⟨path.trans q.kernelDetour.span,q.ready,q.kernel sa,kept.trans keep,
      data.trans q.data,mt.trans res,hf.trans q.trip.restore.frame⟩,q.consumes⟩

private theorem saveF (env : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e p b)
    (ip : b.cpu.RIP = 0x2074b0) (arg : b.cpu.GPR[7] = slot p) :
    BeforeCost e sig (Ctl (Rx (SaveP w e sig p))) 1 k b
      (fun _ c => SlotModel.Selected w e p c ∧ SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ c.cpu.RIP = 0x2074b4 ∧ c.cpu.GPR = b.cpu.GPR ∧
        memLoad c.cpu.external (slot p + 24) 32 = b.cpu.MXCSR ∧
        Frame (OutsideSave p) b.cpu.external c.cpu.external) := by
  refine afterPausesF (SlotModel.kernelHandler env) sel.ready sel.kernel
    (ip.symm ▸ save_code.1) (skipAt ip (by decide)) (by rw [ip]; unfold Before; decide)
    (by rw [ip]; decide)
    (fun _ _ _ _ _ pause sk => ⟨.inl (.inl pause),NicAdmin.Mac.pause pause,
      pause.stable.mono fun _ hp => hp.1,sk⟩) ?_
  intro j a _ path ha sa ka da mt fr clear
  have regs : a.cpu.GPR = b.cpu.GPR := mt.regs
  have loc := mt.pc.trans ip
  have src : a.cpu.GPR[7] = slot p := by rw [regs,arg]
  obtain ⟨c,o,r⟩ := save_live ha clear env loc p src
  obtain ⟨eq,memory,foot⟩ := fx_save_kept env ha clear loc src r
  have keep := ka.trans r.kept
  have data := da.trans ((SlotModel.DataKept.raise a (sig j)).trans (.fixed eq))
  have mem := memory (SlotModel.memoryStable ha.world sel.memory fr ha.backed)
  have outside : Frame (OutsideSave p) b.cpu.external c.cpu.external :=
    (mt.mem.mono fun _ hp => hp.1).trans
      (foot.mono fun _ hp => ⟨Inputs.stable ha.world hp.1,hp.2⟩)
  have tables : Frame BootPT.area b.cpu.external c.cpu.external := by
    refine outside.mono fun q hq => ⟨fx_table_input hq,?_⟩
    intro hit
    have := Save.region_bounds p hit
    unfold BootPT.area at hq
    omega
  have after : SlotModel.Selected w e p c :=
    ⟨r.ready,(sa.raise (sig j)).fixed eq,sel.system.transfer keep.regs,
      r.ready.image sel.image tables,keep.root.trans sel.root,mem,
      by rw [data.debugctl]; exact sel.off⟩
  have mx := pauses_mxcsr path
  have chk : SaveCheck w e sig p j a c o := .inr ⟨ha,clear,loc,src,r⟩
  exact ⟨c,o,r.edge,⟨chk,(NicAdmin.Mac.save r (chk.replays env)).1,foot,skipAt loc (by decide)⟩,
    ⟨after,keep,data,r.mxcsr.trans mx,r.pc,r.regs.trans regs,r.image.trans mx,outside⟩,r.carry⟩

private theorem retF (env : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e p b)
    (inst : SlotModel.Site pc Form.ret) (ip : b.cpu.RIP = pc)
    (noPc : pc ≠ KernelLinkMap.pinned.execCloexecPc) (noRx : Before pc) (head : pc ≠ 0x20265b)
    (stack : Inside Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    BeforeCost e sig (Ctl (Rx (RetP w e sig))) 1 k b
      (fun _ c => SlotModel.Selected w e p c ∧ SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ c.cpu.RIP = ret ∧ c.cpu.GPR[4] = b.cpu.GPR[4] + 8 ∧
        KeepsRegs [4] b.cpu.GPR c.cpu.GPR ∧
        Frame (Resume.StableByte w) b.cpu.external c.cpu.external) := by
  refine afterPausesF (SlotModel.kernelHandler env) sel.ready sel.kernel
    (ip.symm ▸ inst.bytes.1) (skipAt ip noPc) (ip.symm ▸ noRx)
    (fun eq => head (ip.symm.trans eq))
    (fun _ _ _ _ _ pause sk => ⟨.inl pause,NicAdmin.Mac.pause pause,pause.stable,sk⟩) ?_
  intro j a _ path ha sa ka da mt fr clear
  have loc : a.cpu.RIP = pc := mt.pc.trans ip
  have site : SlotModel.Site a.cpu.RIP Form.ret := loc.symm ▸ inst
  have guard : Form.ret.guard (view b) := ⟨stack,word.symm ▸ low⟩
  obtain ⟨g,eq⟩ := site.stable mt guard
  obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ := SlotModel.ordinary ha clear site g
  have r : SlotModel.Retirement w e sig j a c o Form.ret :=
    ⟨ha,sa.segments,clear,site,g,tracked,t,issue,svc⟩
  have before : RunMac.BeforeStore e (raiseSignal (sig j) a) :=
    SlotModel.LoaderBoundary.beforeStore issue NicExec.SafeJournal.nil
  rw [eq] at res
  have out := (mt.apply _).trans res
  have regs : c.cpu.GPR = (view b).put 4 ((view b).sp + 8) := out.regs
  have keep := ka.trans r.kept
  have data := da.trans r.data
  have stable := fr.trans (ret_stable r)
  have tables : Frame BootPT.area b.cpu.external c.cpu.external :=
    stable.mono fun _ h => Inputs.stable ha.world (fx_table_input h)
  have after : SlotModel.Selected w e p c :=
    ⟨post,r.kernel sa,sel.system.transfer keep.regs,post.image sel.image tables,
      keep.root.trans sel.root,SlotModel.memoryStable ha.world sel.memory stable post.backed,
      by rw [data.debugctl]; exact sel.off⟩
  refine ⟨c,o,edge,⟨.inr ⟨_,r⟩,before,ret_stable r,skipAt loc noPc⟩,
    ⟨after,keep,data,(r.mxcsrOf (fun _ => rfl)).trans
    (pauses_mxcsr path),out.pc.trans word,?_,?_,stable⟩,carry⟩
  · rw [regs]; simp [View.put,View.sp,View.reg,view]
  · intro l hl away
    simp at away
    rw [regs]
    simp [View.put,Ne.symm away,view]

theorem forkSaveBefore (env : EnvValid c6iMetalLayout e)
    (sel : SlotModel.Selected w e p b) (mt : Direct.Matches x (view b))
    (ip : x.pc = 0x2074b0) (src : x.regs[7] = slot p)
    (sp : x.regs[4] = 0x123fee8) (word : memLoad x.ram 0x123fee8 64 = 0x20148c) :
    Cost e sig (Ctl (Rx (SaveP w e sig p))) 2 k b
      (fun _ c => SlotModel.Selected w e p c ∧ SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ SavedReturn p x 0x20148c b.cpu.MXCSR (view c) ∧
        c.cpu.GPR[4] = 0x123fef0) := by
  refine Resume.PlanCost.map (P := WithBefore (Ctl (Rx (SaveP w e sig p)))) ?_
    (fun _ _ _ _ _ step => ⟨step.1,step.2.2⟩)
  have arg : b.cpu.GPR[7] = slot p := (congrArg (·[7]) mt.regs).trans src
  refine Resume.PlanCost.bind (m := 1) (saveF (k := k) env sel (mt.pc.trans ip) arg) ?_
  rintro j a ⟨sa,ka,da,mx,pcA,regs,image,fr⟩
  have eq : a.cpu.GPR = x.regs := regs.trans mt.regs
  have pos : a.cpu.GPR[4] = 0x123fee8 := by rw [eq,sp]
  have out : Frame (OutsideSave p) x.ram a.cpu.external :=
    (mt.mem.mono fun _ hp => hp.1).trans fr
  have area := savedStack (a := 0x123fee8) p (by decide) (by decide)
  have stack : Inside Inputs a.cpu.GPR[4] 8 := by rw [pos]; exact area.mono fun _ hp => hp.1
  have rd : memLoad a.cpu.external a.cpu.GPR[4] 64 = 0x20148c := by
    rw [pos,out.load (n := 64) area,word]
  have plan := retF (sig := sig) (k := j) env sa ip2074b4 pcA (by decide) (by unfold Before; decide)
    (by decide) stack rd (by decide)
  refine (Resume.PlanCost.map plan (Q := WithBefore (Ctl (Rx (SaveP w e sig p))))
    (fun _ _ _ _ _ step => ⟨⟨⟨⟨.inl step.1.1.1.1,step.1.1.1.2.1,
      step.1.1.1.2.2.1.mono fun _ hp => hp.1,step.1.1.1.2.2.2⟩,step.1.1.2⟩,step.1.2⟩,step.2⟩)).weaken ?_
  rintro _ c ⟨sc,kc,dc,fp,loc,rsp,keep,stable⟩
  have mem : Frame Inputs a.cpu.external c.cpu.external :=
    stable.mono fun _ => Inputs.stable sc.ready.world
  refine ⟨sc,ka.trans kc,da.trans dc,fp.trans mx,
    ⟨loc,rsp.trans (by rw [eq]),eq ▸ keep,out.trans (mem.mono fun _ hp => hp.1),?_⟩,
    rsp.trans (by rw [pos]; rfl)⟩
  have frame : Frame (Save.region p) a.cpu.external c.cpu.external :=
    mem.mono fun _ hp => .inl (Save.region_workspace p hp)
  exact (frame.load (Save.region_part p 24 4 (by decide))).trans image

end Kernel.Proofs.Direct.Schedule.Family
