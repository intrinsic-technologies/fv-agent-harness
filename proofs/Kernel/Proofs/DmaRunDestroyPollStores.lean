import Kernel.Proofs.DmaRunDestroyPollStep
import Kernel.Proofs.SysCallAdminReplySites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {K : Addr → Prop} {x : View} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {k h : Nat} {pc pc' : Addr} {b c : PlatformState} {z : View}

def replyWord (b : PlatformState) := memLoad (view b).ram 0x123fe50 64

omit [Kernel.Proofs.NetworkConfig] in
theorem wordSame (fr : Frame (fun p => Inputs p) (view b).ram (view c).ram) :
    replyWord c = replyWord b :=
  fr.load (n := 64) (inputArea (by decide) (by decide))

omit [Kernel.Proofs.NetworkConfig] in
theorem tailFrame {m n : Ram} (fr : Frame (fun p => ¬ Window 0x123fe58 56 p) m n) :
    Frame (fun p => ¬ Window 0x123fe50 64 p) m n :=
  fr.mono fun _ hp bad => hp (by unfold Window at *; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem tailWord {y : View} (my : Matches y (view c))
    (fr : Frame (fun p => ¬ Window 0x123fe58 56 p) (view b).ram y.ram) :
    replyWord c = replyWord b := by
  unfold replyWord
  rw [my.mem.load (n := 64) (inputArea (b := 0x123fe50) (by decide) (by decide))]
  exact fr.load (n := 64) ⟨by decide,by decide,fun p lo hi w => by
    simp only [BitVec.reduceToNat] at hi
    unfold Window at w
    omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem storeHeaderA (hK : ∀ q, K q → ¬ Area q) (ip : x.pc = 0x209ea0)
    (si : x.regs[6] = 0x123fe50) :
    OtherCert K 1 x (fun y => y.pc = 0x209ea3 ∧ y.regs = x.regs ∧
      Frame (fun p => ¬ Window 0x123fe50 64 p) x.ram y.ram ∧
      memLoad y.ram 0x123fe50 64 = x.regs[1]) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ NicAdmin.Submit.Reply.ip209ea0 rfl unchanged rfl) with
    [Form.store64,si]
  · exact areaInside (by decide) (by decide)
  · exact avoidArea hK _ (by decide) (by decide) _
  refine .done ⟨rfl,rfl,Frame.afterWrite _ _ _ (.refl _) (by decide) ?_,read_back _ _ _ (by decide) (by decide)⟩
  intro p hp lo hi
  exact hp ⟨by simp at lo; omega,by simp at hi; omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem tailStoreEab (hK : ∀ q, K q → ¬ Area q) (ip : x.pc = 0x209eab)
    (si : x.regs[6] = 0x123fe50) :
    OtherCert K 1 x (fun y => y.pc = 0x209eaf ∧ y.regs = x.regs ∧
      Frame (fun p => ¬ Window 0x123fe58 56 p) x.ram y.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ NicAdmin.Submit.Reply.ip209eab rfl unchanged rfl) with
    [Form.store64,si]
  · exact areaInside (by decide) (by decide)
  · exact avoidArea hK _ (by decide) (by decide) _
  refine .done ⟨rfl,rfl,Frame.afterWrite _ _ _ (.refl _) (by decide) ?_⟩
  intro p hp lo hi
  exact hp ⟨by simp at lo; omega,by simp at hi; omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem tailStoreEb7 (hK : ∀ q, K q → ¬ Area q) (ip : x.pc = 0x209eb7)
    (si : x.regs[6] = 0x123fe50) :
    OtherCert K 1 x (fun y => y.pc = 0x209ebb ∧ y.regs = x.regs ∧
      Frame (fun p => ¬ Window 0x123fe58 56 p) x.ram y.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ NicAdmin.Submit.Reply.ip209eb7 rfl unchanged rfl) with
    [Form.store64,si]
  · exact areaInside (by decide) (by decide)
  · exact avoidArea hK _ (by decide) (by decide) _
  refine .done ⟨rfl,rfl,Frame.afterWrite _ _ _ (.refl _) (by decide) ?_⟩
  intro p hp lo hi
  exact hp ⟨by simp at lo; omega,by simp at hi; omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem tailStoreEc3 (hK : ∀ q, K q → ¬ Area q) (ip : x.pc = 0x209ec3)
    (si : x.regs[6] = 0x123fe50) :
    OtherCert K 1 x (fun y => y.pc = 0x209ec7 ∧ y.regs = x.regs ∧
      Frame (fun p => ¬ Window 0x123fe58 56 p) x.ram y.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ NicAdmin.Submit.Reply.ip209ec3 rfl unchanged rfl) with
    [Form.store64,si]
  · exact areaInside (by decide) (by decide)
  · exact avoidArea hK _ (by decide) (by decide) _
  refine .done ⟨rfl,rfl,Frame.afterWrite _ _ _ (.refl _) (by decide) ?_⟩
  intro p hp lo hi
  exact hp ⟨by simp at lo; omega,by simp at hi; omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem tailStoreEcf (hK : ∀ q, K q → ¬ Area q) (ip : x.pc = 0x209ecf)
    (si : x.regs[6] = 0x123fe50) :
    OtherCert K 1 x (fun y => y.pc = 0x209ed3 ∧ y.regs = x.regs ∧
      Frame (fun p => ¬ Window 0x123fe58 56 p) x.ram y.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ NicAdmin.Submit.Reply.ip209ecf rfl unchanged rfl) with
    [Form.store64,si]
  · exact areaInside (by decide) (by decide)
  · exact avoidArea hK _ (by decide) (by decide) _
  refine .done ⟨rfl,rfl,Frame.afterWrite _ _ _ (.refl _) (by decide) ?_⟩
  intro p hp lo hi
  exact hp ⟨by simp at lo; omega,by simp at hi; omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem tailStoreEdb (hK : ∀ q, K q → ¬ Area q) (ip : x.pc = 0x209edb)
    (si : x.regs[6] = 0x123fe50) :
    OtherCert K 1 x (fun y => y.pc = 0x209edf ∧ y.regs = x.regs ∧
      Frame (fun p => ¬ Window 0x123fe58 56 p) x.ram y.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ NicAdmin.Submit.Reply.ip209edb rfl unchanged rfl) with
    [Form.store64,si]
  · exact areaInside (by decide) (by decide)
  · exact avoidArea hK _ (by decide) (by decide) _
  refine .done ⟨rfl,rfl,Frame.afterWrite _ _ _ (.refl _) (by decide) ?_⟩
  intro p hp lo hi
  exact hp ⟨by simp at lo; omega,by simp at hi; omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem tailStoreEe7 (hK : ∀ q, K q → ¬ Area q) (ip : x.pc = 0x209ee7)
    (si : x.regs[6] = 0x123fe50) :
    OtherCert K 1 x (fun y => y.pc = 0x209eeb ∧ y.regs = x.regs ∧
      Frame (fun p => ¬ Window 0x123fe58 56 p) x.ram y.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ NicAdmin.Submit.Reply.ip209ee7 rfl unchanged rfl) with
    [Form.store64,si]
  · exact areaInside (by decide) (by decide)
  · exact avoidArea hK _ (by decide) (by decide) _
  refine .done ⟨rfl,rfl,Frame.afterWrite _ _ _ (.refl _) (by decide) ?_⟩
  intro p hp lo hi
  exact hp ⟨by simp at lo; omega,by simp at hi; omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem tailStoreEeb (hK : ∀ q, K q → ¬ Area q) (ip : x.pc = 0x209eeb)
    (si : x.regs[6] = 0x123fe50) :
    OtherCert K 1 x (fun y => y.pc = 0x209eef ∧ y.regs = x.regs ∧
      Frame (fun p => ¬ Window 0x123fe58 56 p) x.ram y.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ NicAdmin.Submit.Reply.ip209eeb rfl unchanged rfl) with
    [Form.store64,si]
  · exact areaInside (by decide) (by decide)
  · exact avoidArea hK _ (by decide) (by decide) _
  refine .done ⟨rfl,rfl,Frame.afterWrite _ _ _ (.refl _) (by decide) ?_⟩
  intro p hp lo hi
  exact hp ⟨by simp at lo; omega,by simp at hi; omega⟩

theorem tailRB (handler : KernelHandler w e sig) (inv : RB w e z h pc b)
    (cert : OtherCert (Widen PollP) 1 (view b) (fun y => y.pc = pc' ∧ y.regs = (view b).regs ∧
      Frame (fun p => ¬ Window 0x123fe58 56 p) (view b).ram y.ram)) :
    Resume.PlanCost e sig (PollTick w e sig) 1 k b (fun _ c => RB w e z h pc' c ∧ replyWord c = replyWord b) :=
  (repSeg handler inv.toRep cert).weaken fun ⟨rc,kc,y,⟨ip,regs,fr⟩,my⟩ =>
    ⟨⟨⟨inv.toRep.afterSeg rc kc ip my regs (tailFrame fr),by rw [my.regs,regs]; exact inv.bx,
      by rw [my.regs,regs]; exact inv.tag,by rw [my.regs,regs]; exact inv.ax⟩,
      by rw [my.regs,regs]; exact inv.si⟩,tailWord my fr⟩

theorem tailRC (handler : KernelHandler w e sig) (inv : RC w e z h pc b)
    (cert : OtherCert (Widen PollP) 1 (view b) (fun y => y.pc = pc' ∧ y.regs = (view b).regs ∧
      Frame (fun p => ¬ Window 0x123fe58 56 p) (view b).ram y.ram)) :
    Resume.PlanCost e sig (PollTick w e sig) 1 k b (fun _ c => RC w e z h pc' c ∧ replyWord c = replyWord b) :=
  (repSeg handler inv.toRep cert).weaken fun ⟨rc,kc,y,⟨ip,regs,fr⟩,my⟩ =>
    ⟨⟨inv.toRep.afterSeg rc kc ip my regs (tailFrame fr),by rw [my.regs,regs]; exact inv.bx,
      by rw [my.regs,regs]; exact inv.tag,by rw [my.regs,regs]; exact inv.si⟩,tailWord my fr⟩

theorem tailProbeRB {r : BitVec 3} {d : BitVec 32} (handler : KernelHandler w e sig)
    (inv : RB w e z h pc b)
    (site : ∀ p, HighCert.Site (fun _ => True) pc
      (IngressFilter.AdminRead.read64X p 0x48 r (.sib 7 (some 0) 0 (.d32 d))))
    (bound : Inside FlowCert.Dma (0x1601000#64 + bump (h*64) + d.signExtend 64) 8)
    (next : pc + 8 = pc')
    (dst : ∀ j, j = 0 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 →
      (gprIndex (Form.operandReg 0x48 r) : Nat) ≠ j)
    (win : Inside (Window 0x1602000 2048) (0x1601000#64 + bump (h*64) + d.signExtend 64) 8)
    (hx : pc ≠ KernelLinkMap.pinned.execCloexecPc := by decide)
    (hr : pc ≠ KernelLinkMap.pinned.rxCopyEntryPc := by decide)
    (mx : ∀ p t, ((IngressFilter.AdminRead.read64X p 0x48 r (.sib 7 (some 0) 0 (.d32 d))).book t).MXCSR =
      t.MXCSR := by intro p t; rfl) :
    Resume.PlanCost e sig (PollTick w e sig) 1 k b (fun _ c => RB w e z h pc' c ∧ replyWord c = replyWord b) :=
  (replyProbe handler inv.toRep inv.ax site bound next win hx hr mx).weaken fun ⟨rc,kc,ip,keep,fr⟩ =>
    ⟨⟨⟨inv.toRep.afterProbe rc kc ip keep fr (dst 4 (by simp)) (dst 5 (by simp)) (dst 7 (by simp)),
      (keep 3 (by decide) (dst 3 (by simp))).trans inv.bx,
      (keep 8 (by decide) (dst 8 (by simp))).trans inv.tag,
      (keep 0 (by decide) (dst 0 (by simp))).trans inv.ax⟩,
      (keep 6 (by decide) (dst 6 (by simp))).trans inv.si⟩,wordSame fr⟩

theorem tailProbeRBC {d : BitVec 32} (handler : KernelHandler w e sig) (inv : RB w e z h pc b)
    (site : ∀ p, HighCert.Site (fun _ => True) pc
      (IngressFilter.AdminRead.read64X p 0x48 0 (.sib 7 (some 0) 0 (.d32 d))))
    (bound : Inside FlowCert.Dma (0x1601000#64 + bump (h*64) + d.signExtend 64) 8)
    (next : pc + 8 = pc')
    (win : Inside (Window 0x1602000 2048) (0x1601000#64 + bump (h*64) + d.signExtend 64) 8)
    (hx : pc ≠ KernelLinkMap.pinned.execCloexecPc := by decide)
    (hr : pc ≠ KernelLinkMap.pinned.rxCopyEntryPc := by decide)
    (mx : ∀ p t, ((IngressFilter.AdminRead.read64X p 0x48 0 (.sib 7 (some 0) 0 (.d32 d))).book t).MXCSR =
      t.MXCSR := by intro p t; rfl) :
    Resume.PlanCost e sig (PollTick w e sig) 1 k b (fun _ c => RC w e z h pc' c ∧ replyWord c = replyWord b) :=
  (replyProbe handler inv.toRep inv.ax site bound next win hx hr mx).weaken fun ⟨rc,kc,ip,keep,fr⟩ =>
    ⟨⟨inv.toRep.afterProbe rc kc ip keep fr (by decide) (by decide) (by decide),
      (keep 3 (by decide) (by decide)).trans inv.bx,(keep 8 (by decide) (by decide)).trans inv.tag,
      (keep 6 (by decide) (by decide)).trans inv.si⟩,wordSame fr⟩

theorem replyTail (handler : KernelHandler w e sig) (hh : h < 13)
    (s5 : RB w e z h 0x209ea3 b) :
    Resume.PlanCost e sig (PollTick w e sig) 13 k b (fun _ c =>
      RC w e z h 0x209eef c ∧ replyWord c = replyWord b) := by
  refine (tailProbeRB handler s5 (pc' := 0x209eab) ip209ea3 (wordea3 hh) (by decide) (fun j hj => by rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    (acqWin hh (by decide +kernel))).bind (m := 12) ?_
  rintro j6 c6 ⟨s6,w6⟩
  refine (tailRB handler s6 (tailStoreEab (fun q k => PollArea.area (PollP.area k)) s6.ip s6.si)).bind (m := 11) ?_
  rintro j7 c7 ⟨s7,w7⟩
  refine (tailProbeRB handler s7 (pc' := 0x209eb7) ip209eaf (wordeaf hh) (by decide) (fun j hj => by rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    (acqWin hh (by decide +kernel))).bind (m := 10) ?_
  rintro j8 c8 ⟨s8,w8⟩
  refine (tailRB handler s8 (tailStoreEb7 (fun q k => PollArea.area (PollP.area k)) s8.ip s8.si)).bind (m := 9) ?_
  rintro j9 c9 ⟨s9,w9⟩
  refine (tailProbeRB handler s9 (pc' := 0x209ec3) ip209ebb (wordebb hh) (by decide) (fun j hj => by rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    (acqWin hh (by decide +kernel))).bind (m := 8) ?_
  rintro j10 c10 ⟨s10,w10⟩
  refine (tailRB handler s10 (tailStoreEc3 (fun q k => PollArea.area (PollP.area k)) s10.ip s10.si)).bind (m := 7) ?_
  rintro j11 c11 ⟨s11,w11⟩
  refine (tailProbeRB handler s11 (pc' := 0x209ecf) ip209ec7 (wordec7 hh) (by decide) (fun j hj => by rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    (acqWin hh (by decide +kernel))).bind (m := 6) ?_
  rintro j12 c12 ⟨s12,w12⟩
  refine (tailRB handler s12 (tailStoreEcf (fun q k => PollArea.area (PollP.area k)) s12.ip s12.si)).bind (m := 5) ?_
  rintro j13 c13 ⟨s13,w13⟩
  refine (tailProbeRB handler s13 (pc' := 0x209edb) ip209ed3 (worded3 hh) (by decide) (fun j hj => by rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    (acqWin hh (by decide +kernel))).bind (m := 4) ?_
  rintro j14 c14 ⟨s14,w14⟩
  refine (tailRB handler s14 (tailStoreEdb (fun q k => PollArea.area (PollP.area k)) s14.ip s14.si)).bind (m := 3) ?_
  rintro j15 c15 ⟨s15,w15⟩
  refine (tailProbeRBC handler s15 (pc' := 0x209ee7) ip209edf (wordedf hh) (by decide) (acqWin hh (by decide +kernel))).bind (m := 2) ?_
  rintro j16 c16 ⟨s16,w16⟩
  refine (tailRC handler s16 (tailStoreEe7 (fun q k => PollArea.area (PollP.area k)) s16.ip s16.si)).bind (m := 1) ?_
  rintro j17 c17 ⟨s17,w17⟩
  refine (tailRC handler s17 (tailStoreEeb (fun q k => PollArea.area (PollP.area k)) s17.ip s17.si)).weaken ?_
  rintro _ c ⟨out,w18⟩
  refine ⟨out,?_⟩
  rw [w18,w17,w16,w15,w14,w13,w12,w11,w10,w9,w8,w7,w6]

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X
