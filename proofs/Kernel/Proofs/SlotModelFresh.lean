import Kernel.Proofs.SlotModelSelected
import Kernel.Proofs.SysTransitionFresh

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
variable {b : PlatformState} {i : Fin 16} {s : TraceStates} {ip : Addr} {x y z u : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem Fresh.tables (h : Fresh i x y) : Frame BootPT.area x.ram y.ram := by
  apply h.frame.mono
  intro p hp
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  unfold BootPT.area at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem savedInside (i : Fin 16) (a : Nat) (ha : a < 22) :
    Inside Inputs (cell (procTF i) a) 8 := by
  have nat := procTF_nat i
  have off : (cell (procTF i) a).toNat = (procTF i).toNat + 8*a :=
    addr_sum _ _ (by omega)
  refine ⟨by omega,by omega,fun p lo hi => ?_⟩
  exact Workspace.input (.inl (by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem retInside : Inside Inputs 0x123ff48 8 :=
  ⟨by decide,by decide,fun _ lo hi => Workspace.input (.inr (.inl
    ⟨Nat.le_trans (by decide) lo,Nat.lt_of_lt_of_le hi (by decide)⟩))⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Fresh.afterPush (h : Fresh i x y) : Fresh i x {y with ram := pushed y} := by
  have sp : y.regs[4] - 8 = 0x123ff10 := by rw [h.spAt]; rfl
  refine ⟨⟨h.pc,h.proc,h.lo,h.hi,h.returnWord,h.low⟩,h.spAt,h.bx,h.base,h.stride,?_,?_,?_⟩
  · change WordAt (pushed y) _ _
    unfold pushed
    rw [sp]
    exact h.ret.past _ _ (by decide)
  · intro a ha
    change WordAt (pushed y) _ _
    unfold pushed
    rw [sp]
    apply (h.words a ha).past
    have nat := procTF_nat i
    have off : (cell (procTF i) a).toNat = (procTF i).toNat + 8*a :=
      addr_sum _ _ (by omega)
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · change Frame _ _ (pushed y)
    unfold pushed
    rw [sp]
    apply Frame.afterWrite _ _ _ h.frame (by decide)
    intro p out lo hi
    exact out.2.1 (by unfold Window; simp only [BitVec.reduceToNat] at lo hi; omega)

structure SavedAt (s : TraceStates) (j : Nat) (i : Fin 16) (x z : View) : Prop where
  sp : z.regs[4] = 0x123ff18
  word : memLoad z.ram z.regs[4] 64 = 0x200cae
  bx : z.regs[3] = stackTF
  base : z.regs[14] = procAddr i
  stride : z.regs[15] = Schedule.stride i
  ret : WordAt z.ram 0x123ff48 0x2070b2
  words : ∀ a, a < 22 → WordAt z.ram (cell (procTF i) a) (trapWord x.regs a)
  guards : Frame GuardBytes (s j).cpu.external z.ram

theorem Fresh.serviced (h : Fresh i x y) (orig : Origin s j i ip x)
    (ram : Frame Inputs y.ram z.ram)
    (sp : z.regs[4] = y.regs[4]) (bx : z.regs[3] = y.regs[3])
    (base : z.regs[14] = y.regs[14]) (stride : z.regs[15] = y.regs[15]) :
    SavedAt s j i x z := by
  refine ⟨sp.trans h.spAt,?_,bx.trans h.bx,base.trans h.base,stride.trans h.stride,
    h.ret.frame ram retInside.byte,fun a ha => (h.words a ha).frame ram (savedInside i a ha).byte,
    (orig.guards.trans h.guards).trans (ram.mono fun _ => GuardBytes.input)⟩
  rw [sp]
  exact (ram.load h.toCaller.top).trans h.word

structure FreshAt (s : TraceStates) (j : Nat) (i : Fin 16) (x z : View) : Prop
    extends SavedAt s j i x z where
  call : Caller i 0x200cae z
  nr : number z = regRax (s j).cpu
  first : saved z 0x248 = regRdi (s j).cpu
  second : saved z 0x250 = regRsi (s j).cpu
  third : saved z 0x258 = regRdx (s j).cpu
  fourth : saved z 0x228 = (s j).cpu.GPR[10]
  fifth : saved z 0x238 = (s j).cpu.GPR[8]

theorem Fresh.atBoundary (h : Fresh i x y) (orig : Origin s j i ip x)
    (mt : Matches y z) : FreshAt s j i x z := by
  have atZ := h.serviced orig (z := z) mt.mem (by rw [mt.regs]) (by rw [mt.regs])
    (by rw [mt.regs]) (by rw [mt.regs])
  have same (off : Nat) (bound : off + 8 ≤ 912) : saved z off = saved y off := by
    unfold saved
    rw [mt.regs]
    exact mt.mem.load (h.toCaller.field bound)
  have call : Caller i 0x200cae z :=
    ⟨mt.pc.trans h.pc,by rw [mt.regs]; exact h.proc,by rw [mt.regs]; exact h.lo,
      by rw [mt.regs]; exact h.hi,atZ.word,h.low⟩
  obtain ⟨nr,di,si,dx,r10,r8⟩ := h.user _ orig.regs
  exact ⟨atZ,call,(same 0x270 (by decide)).trans nr,(same 0x248 (by decide)).trans di,
    (same 0x250 (by decide)).trans si,(same 0x258 (by decide)).trans dx,
    (same 0x228 (by decide)).trans r10,(same 0x238 (by decide)).trans r8⟩

structure AuthorizedAt (s : TraceStates) (j : Nat) (i : Fin 16) (x z : View) : Prop
    extends SavedAt s j i x z where
  pc : z.pc = handler (regRax (s j).cpu).toNat
  proc : z.regs[7] = 0x20d210
  first : z.regs[6] = regRdi (s j).cpu
  second : z.regs[2] = regRsi (s j).cpu

theorem Fresh.authorizedAt (h : Fresh i x y) (orig : Origin s j i ip x)
    (dispatch : Handler y (regRax (s j).cpu).toNat 0x200cae u)
    (proc : u.regs[7] = 0x20d210) (di : u.regs[6] = regRdi (s j).cpu)
    (si : u.regs[2] = regRsi (s j).cpu) (mt : Matches u z) :
    AuthorizedAt s j i x z := by
  have ram := mt.mem
  rw [dispatch.mem] at ram
  refine ⟨h.afterPush.serviced orig (z := z) ram ?_ ?_ ?_ ?_,mt.pc.trans dispatch.pc,
    by rw [mt.regs,proc],by rw [mt.regs,di],by rw [mt.regs,si]⟩
  all_goals rw [mt.regs]
  · exact dispatch.keep 4 (by decide) (by decide)
  · exact dispatch.keep 3 (by decide) (by decide)
  · exact dispatch.keep 14 (by decide) (by decide)
  · exact dispatch.keep 15 (by decide) (by decide)

theorem AuthorizedAt.permitted (h : AuthorizedAt s j i x z) (orig : Origin s j i ip x)
    (svc : Transport.service lm s j) : Permitted i z :=
  (permitted_iff orig.roles orig.entered orig.runnable orig.current h.guards).mpr svc

omit [Kernel.Proofs.NetworkConfig] in
theorem AuthorizedAt.tx (h : AuthorizedAt s j i x z) (nr : regRax (s j).cpu = 34) :
    z.pc = 0x2094b0 := by
  rw [h.pc,nr]
  rfl

theorem Origin.freshPlan (orig : Origin s j i ip x) (he : EnvValid c6iMetalLayout e)
    (sel : SlotModel.Selected w e i b) (mt : Matches x (view b)) :
    Resume.PlanCost e sig (KernelChecked w e sig) 162 k b (fun _ c =>
      SlotModel.Selected w e i c ∧ Kept b c ∧ DataKept b c ∧ FreshAt s j i x (view c)) := by
  apply (sel.follow (sig := sig) (k := k) he orig.fresh mt (fun _ h => h.tables)).weaken
  rintro _ c ⟨state,keep,data,y,h,my⟩
  exact ⟨state,keep,data,h.atBoundary orig my⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
