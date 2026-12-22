import Kernel.Proofs.FamilyForkEdge
import Kernel.Proofs.AssemblyPhysicalSeek
import Kernel.Proofs.AssemblyPhysicalLeaf
import Kernel.Proofs.NicBarNetProtected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open FxState
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k j : Nat}
  {a b c : PlatformState} {p : Fin 16} {x : View} {pc ret : Addr} {o : StepObs}

abbrev Rx (P : Check) : Check := fun k a c o => P k a c o ∧ a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc ∧
  a.cpu.RIP ≠ 0x20265b

theorem afterPausesRx {P : Check} {R : Resume.Post} (handler : SlotModel.KernelHandler w e sig)
    (h : SlotModel.Ready w e b) (seg : SlotModel.KernelState b) (text : inText b.cpu.RIP)
    (no : Registry.PC.skip b) (rx : b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (head : b.cpu.RIP ≠ 0x20265b)
    (check : ∀ k a c o, Edge e sig k a c o → SlotModel.KernelInterruption w e sig k a c o →
      Registry.PC.skip a → P k a c o)
    (step : ∀ {k a}, i ≤ k → Span e sig (SlotModel.KernelInterruption w e sig) i b k a →
      SlotModel.Ready w e a → SlotModel.KernelState a → SlotModel.Kept b a →
      SlotModel.DataKept b a → Direct.Matches (view b) (view a) →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig k) a) →
      ∃ c o, Edge e sig k a c o ∧ P k a c o ∧ R (k+1) c ∧ Resume.Carries sig k a c) :
    Resume.PlanCost e sig (Ctl (Rx P)) 1 i b R := by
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
    exact ⟨c,o,edge,⟨⟨chk,(fun eq => rx (ip.symm.trans eq)),fun eq => head (ip.symm.trans eq)⟩,fun _ => ip.symm ▸ text,ha.masked⟩,
      post,carry⟩
  · rintro k a _ _ ⟨path,ha,sa,kept,data,mt,hf⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    obtain ⟨d,c,o,r,q⟩ := handler ha sa.segments (ip.symm ▸ text) go
    obtain ⟨keep,res⟩ := SlotModel.Kept.resume ha q.ready q.trip q.mx
    have leave : Registry.PC.skip d := by
      unfold Registry.PC.skip
      rw [q.trip.delivery.rip]
      decide
    have away : d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
      rw [q.trip.delivery.rip]
      decide
    exact ⟨_,c,q.trip.detour
        ⟨⟨check _ _ _ _ q.trip.enter (.enter q) (fun eq => no (ip.symm.trans eq)),
          (fun eq => rx (ip.symm.trans eq)),fun eq => head (ip.symm.trans eq)⟩,fun _ => ip.symm ▸ text,ha.masked⟩
        ⟨⟨check _ _ _ _ q.trip.leave (.leave q) leave,away,by rw [q.trip.delivery.rip]; decide⟩,Registry.PC.Journal.entered q⟩,
      ⟨path.trans q.kernelDetour.span,q.ready,q.kernel sa,kept.trans keep,
      data.trans q.data,mt.trans res,hf.trans q.trip.restore.frame⟩,q.consumes⟩

theorem saveRx (env : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e p b)
    (ip : b.cpu.RIP = 0x2074b0) (arg : b.cpu.GPR[7] = slot p) :
    Resume.PlanCost e sig (Ctl (Rx (SaveP w e sig p))) 1 k b
      (fun _ c => SlotModel.Selected w e p c ∧ SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ c.cpu.RIP = 0x2074b4 ∧ c.cpu.GPR = b.cpu.GPR ∧
        memLoad c.cpu.external (slot p + 24) 32 = b.cpu.MXCSR ∧
        Frame (OutsideSave p) b.cpu.external c.cpu.external) := by
  refine afterPausesRx (SlotModel.kernelHandler env) sel.ready sel.kernel
    (ip.symm ▸ save_code.1) (skipAt ip (by decide)) (by rw [ip]; decide)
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

theorem retRx (env : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e p b)
    (inst : SlotModel.Site pc Form.ret) (ip : b.cpu.RIP = pc)
    (noPc : pc ≠ KernelLinkMap.pinned.execCloexecPc) (noRx : pc ≠ FsRun.lm.rxCopyEntryPc)
    (head : pc ≠ 0x20265b)
    (stack : Inside Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (Ctl (Rx (RetP w e sig))) 1 k b
      (fun _ c => SlotModel.Selected w e p c ∧ SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ c.cpu.RIP = ret ∧ c.cpu.GPR[4] = b.cpu.GPR[4] + 8 ∧
        KeepsRegs [4] b.cpu.GPR c.cpu.GPR ∧
        Frame (Resume.StableByte w) b.cpu.external c.cpu.external) := by
  refine afterPausesRx (SlotModel.kernelHandler env) sel.ready sel.kernel
    (ip.symm ▸ inst.bytes.1) (skipAt ip noPc) (fun eq => noRx (ip.symm.trans eq))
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

theorem forkSaveRx (env : EnvValid c6iMetalLayout e)
    (sel : SlotModel.Selected w e p b) (mt : Direct.Matches x (view b))
    (ip : x.pc = 0x2074b0) (src : x.regs[7] = slot p)
    (sp : x.regs[4] = 0x123fee8) (word : memLoad x.ram 0x123fee8 64 = 0x20148c) :
    Resume.PlanCost e sig (Ctl (Rx (SaveP w e sig p))) 2 k b
      (fun _ c => SlotModel.Selected w e p c ∧ SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ SavedReturn p x 0x20148c b.cpu.MXCSR (view c) ∧
        c.cpu.GPR[4] = 0x123fef0) := by
  have arg : b.cpu.GPR[7] = slot p := (congrArg (·[7]) mt.regs).trans src
  refine (saveRx (k := k) env sel (mt.pc.trans ip) arg).bind (m := 1) ?_
  rintro j a ⟨sa,ka,da,mx,pcA,regs,image,fr⟩
  have eq : a.cpu.GPR = x.regs := regs.trans mt.regs
  have pos : a.cpu.GPR[4] = 0x123fee8 := by rw [eq,sp]
  have out : Frame (OutsideSave p) x.ram a.cpu.external :=
    (mt.mem.mono fun _ hp => hp.1).trans fr
  have area := savedStack (a := 0x123fee8) p (by decide) (by decide)
  have stack : Inside Inputs a.cpu.GPR[4] 8 := by rw [pos]; exact area.mono fun _ hp => hp.1
  have rd : memLoad a.cpu.external a.cpu.GPR[4] 64 = 0x20148c := by
    rw [pos,out.load (n := 64) area,word]
  have plan := retRx (sig := sig) (k := j) env sa ip2074b4 pcA (by decide) (by decide) (by decide) stack rd
    (by decide)
  refine (plan.map (Q := Ctl (Rx (SaveP w e sig p)))
    (fun _ _ _ _ _ step => ⟨⟨⟨.inl step.1.1.1,step.1.1.2.1,
      step.1.1.2.2.1.mono fun _ hp => hp.1,step.1.1.2.2.2⟩,step.1.2⟩,step.2⟩)).weaken ?_
  rintro _ c ⟨sc,kc,dc,fp,loc,rsp,keep,stable⟩
  have mem : Frame Inputs a.cpu.external c.cpu.external :=
    stable.mono fun _ => Inputs.stable sc.ready.world
  refine ⟨sc,ka.trans kc,da.trans dc,fp.trans mx,
    ⟨loc,rsp.trans (by rw [eq]),eq ▸ keep,out.trans (mem.mono fun _ hp => hp.1),?_⟩,
    rsp.trans (by rw [pos]; rfl)⟩
  have frame : Frame (Save.region p) a.cpu.external c.cpu.external :=
    mem.mono fun _ hp => .inl (Save.region_workspace p hp)
  exact (frame.load (Save.region_part p 24 4 (by decide))).trans image

omit [Kernel.Proofs.NetworkConfig] in
theorem passive_keep (hw : valid w) (p : Fin 16) {q : Addr}
    (hq : NetRun.DenialVisit.PassiveBytes q) : Resume.StableByte w q ∧ ¬ Save.region p q := by
  refine ⟨Inputs.stable hw hq.input,fun hit => ?_⟩
  have := p.isLt
  unfold Save.region Window at hit
  rw [slot_nat] at hit
  rcases hq with (u|⟨r,hr⟩)|pid|(cl|cl)|budget|admin
  · unfold Window at u; omega
  · have := r.isLt; unfold Window at hr; omega
  · unfold Window at pid; omega
  · unfold Window at cl; omega
  · unfold Window at cl; omega
  · unfold NetRun.BudgetBytes Window at budget; omega
  · unfold Window at admin; omega

end Kernel.Proofs.Direct.Schedule.Family

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.Schedule.Family (Ctl Rx SaveP passive_keep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {p : Fin 16}

theorem SaveRx.effects (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : Ctl (Rx (SaveP w e sig p)) k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (extra : H w e sig b k (traceWith e sig b k) → H w e sig b (k+1) (traceWith e sig b (k+1))) :
    PassiveEffects H w e sig b k := by
  have park := Schedule.Family.SaveP.park he hb.1 edge ⟨h.1.1,h.2⟩ b
  have priv : (traceWith e sig b k).cpu.CPL = 0 := park.2.2.2.2.1.priv
  have guard := save_guard hb rfl edge h.1.1.1
  have fr := h.1.1.2.2.1
  have access : PassiveAccess e sig b k :=
    .inr (.inr ⟨kernel_gap priv,fun _ => guard.1⟩)
  have rows : SlotModel.SysTransition.RowsAt e sig b k := by
    refine SlotModel.SysTransition.RowsAt.frame (fr.mono ?_) ?_
    · intro q row
      have file : Registry.fileBytes q := by
        have := row.bounds
        exact .inr ⟨by omega,by omega⟩
      exact ⟨Inputs.stable hb.1 (Registry.PC.Journal.kept_input (.inr file)),
        fun hit => Schedule.Family.region_off p hit (SlotModel.SysTransition.BootRows.park row)⟩
    rintro _ ⟨_,pc,_⟩
    exact h.1.2.2 pc
  refine ⟨⟨fun _ hit => (h.1.2.1 hit).elim,access,guard.2,?_,rows⟩,?_,?_,?_,extra⟩
  · exact fr.mono fun _ hp => passive_keep hb.1 p (.inr (.inr (.inr hp)))
  · exact fr.mono fun _ hp => passive_keep hb.1 p (.inr (.inr (.inl hp)))
  · exact fr.mono fun _ hp => passive_keep hb.1 p (.inl (.inr hp))
  · exact fr.mono fun _ hp => passive_keep hb.1 p (.inr (.inl hp))

end Kernel.Proofs.Direct.NetRun.DenialVisit
