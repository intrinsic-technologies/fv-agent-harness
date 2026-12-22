import Kernel.Proofs.RoleLoaderSysArchSelected
import Kernel.Proofs.RoleLoaderSysArchReturn
import Kernel.Proofs.UserMapRunMatched
import Kernel.Proofs.AssemblySliceCost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysArch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {j : Nat} {i : Fin 16} {ip : Addr} {s : TraceStates} {x z : View}

def Good (s : TraceStates) (j : Nat) : Prop :=
  Direct.ProcessRun.ArchPrctlOk (regRdi (s j).cpu) (regRsi (s j).cpu)

def ToBase (s : TraceStates) (j : Nat) (i : Fin 16) (x z : View) : Prop :=
  ∃ u t, ArchRoute s j i x u ∧ ProcessRun.ArchAtBase u.regs u.ram i t ∧
    Direct.Schedule.BaseArgs t 0x20752e false t.regs[7] z

theorem acceptedToBase (o : Origin s j i ip x) (nr : regRax (s j).cpu = 21) (good : Good s j) :
    History.Safe.Proof 204 x (ToBase s j i x) := by
  apply AvoidCert.bind (k := 21) (archRoute o nr)
  intro u h
  obtain ⟨target,code,addr,y,f,keep,mem⟩ := h
  have caller := (keep 7 (by decide) (by decide)).trans f.proc
  have sp := (keep 4 (by decide) (by decide)).trans f.spAt
  have ok : Direct.ProcessRun.ArchPrctlOk u.regs[6] u.regs[2] := by
    rw [code,addr]; exact good
  have cur : ramReadU32 u.ram KernelLinkMap.pinned.currentSlotAddr = i.val.toUInt32 := by
    rw [mem]
    exact (same_current (o.guards.trans f.afterPush.guards)).trans o.current
  have active : Direct.UserMap.current u.ram i = true := (Direct.UserMap.current_iff cur i).mpr rfl
  apply AvoidCert.atPc target
  apply AvoidCert.bind (k := 4) (activeEntry u.regs u.flags u.ram i caller ok sp active)
  intro t a
  exact (fsArgs t a.pc).weaken fun z b => ⟨u,t,⟨target,code,addr,y,f,keep,mem⟩,a,b⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem archRamPast (rs : Direct.ProcessRun.Regs) (m : Ram) (i : Fin 16) {a : Addr} {n : Nat}
    (sep : Separate (Direct.ProcessRun.fieldAddr i 736) 8 a (n/8)) :
    memLoad (ProcessRun.archRam rs m i) a n = memLoad m a n :=
  read_past _ _ _ _ _ sep

theorem replyAt (o : Origin s j i ip x) (tb : ToBase s j i x z) {y : View}
    (regs : y.regs = z.regs) (pc : y.pc = 0x207530) (fr : Frame Inputs z.ram y.ram) :
    History.Safe.Proof 18 y (fun v => AtSchedule v ∧ v.ram = memStore y.ram (raxCell i) (0 : Addr)) := by
  obtain ⟨u,t,⟨target,code,addr,y0,f,keep,mem⟩,atb,args⟩ := tb
  have zram : z.ram = ProcessRun.archCalledRam u.regs u.ram i := args.mem.trans atb.ram
  have stackIn (a : Addr) (lo : 0x123ff00 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
      Inside Inputs a 8 :=
    ⟨by omega,by omega,fun p l h => .inr (.inl (.inr (by omega)))⟩
  have ret0 : memLoad u.ram 0x123ff18 64 = 0x200cae := by
    rw [mem,← f.spAt]
    exact f.toCaller.returnWord
  have pos := Direct.ProcessRun.field_nat i (off := 736) (by decide)
  have iLt := i.isLt
  have reg (r : Nat) (hr : r < 32) (n0 : r ∉ [0,1,2]) (n1 : r ∉ [0,1,4,5,7]) (n2 : r ∉ [0,1,2,6,8,9]) :
      y.regs[r] = y0.regs[r] := by
    rw [regs]
    exact (args.keep r hr n0).trans ((atb.keep r hr n1).trans (keep r hr n2))
  refine afterReply y u.regs[5] i pc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [regs]; exact (args.keep 4 (by decide) (by decide)).trans atb.sp
  · rw [fr.load (stackIn _ (by decide) (by decide)),args.mem]; exact atb.fetch
  · rw [fr.load (stackIn _ (by decide) (by decide)),zram]
    direct_readback [ProcessRun.archCalledRam]
  · rw [fr.load (stackIn _ (by decide) (by decide)),zram]
    direct_readback [ProcessRun.archCalledRam]
    exact ProcessRun.archReturnWord i u.regs ret0
  · exact (reg 3 (by decide) (by decide) (by decide) (by decide)).trans f.bx
  · exact (reg 15 (by decide) (by decide) (by decide) (by decide)).trans f.stride
  · rw [fr.load (stackIn _ (by decide) (by decide)),zram]
    direct_readback [ProcessRun.archCalledRam]
    rw [archRamPast _ _ _ (by unfold Separate; rw [pos]; simp; omega),mem]
    exact f.afterPush.ret.read
  · have role : Frame Direct.ProcessRun.RoleBytes (s j).cpu.external u.ram := by
      rw [mem]
      exact (o.guards.trans f.afterPush.guards).mono fun _ hp => .inr hp
    have rpos := Direct.ProcessRun.field_nat i (off := 688) (by decide)
    rw [state_field,fr.load (n := 32) ⟨by rw [rpos]; omega,by rw [rpos]; omega,
      fun p lo hi => SlotModel.Workspace.input (.inl (by rw [rpos] at lo hi; omega))⟩,zram]
    unfold ProcessRun.archCalledRam
    rw [read_past _ _ _ _ _ (by unfold Separate; rw [rpos]; simp; omega),
      read_past _ _ _ _ _ (by unfold Separate; rw [rpos]; simp; omega),
      archRamPast _ _ _ (a := Direct.ProcessRun.fieldAddr i 688) (n := 32)
        (by unfold Separate; rw [pos,rpos]; simp; omega)]
    exact (role.load (n := 32) (Direct.ProcessRun.role_inside i (off := 688) (by decide) (by decide))).trans
      ((Direct.ProcessRun.field_load (s j) i (off := 688) (by decide)).trans
        (congrArg UInt32.toBitVec o.runnable))

end Kernel.Proofs.Direct.SlotModel.SysArch

namespace Kernel.Proofs.Direct.RunGuardCold.SysArch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open SlotModel.SysArch (Good ToBase acceptedToBase)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

structure AtWrite (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) (l : Nat) (c : PlatformState) : Prop where
  run : ∃ k a t d z v, AtDispatchEntry w e sig b j i ip k a ∧
    Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    Span e sig (SlotModel.SysTransition.History.Step w e sig) k a t d ∧ k + 204 ≤ t ∧
    SlotModel.Selected w e i d ∧ SlotModel.Kept a d ∧ SlotModel.DataKept a d ∧
    ToBase (traceWith e sig b) j i (view a) z ∧ Matches z (view d) ∧
    Span e sig (CheckedTick w e sig b) t d l c ∧ t + 1 ≤ l ∧
    Schedule.BasePost w e false v d c

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}

structure AtAnswer (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) (q : Nat) (f : PlatformState) : Prop where
  run : ∃ l c, AtWrite w e sig b j i ip l c ∧
    Span e sig (SlotModel.SysTransition.History.Step w e sig) l c q f ∧ l + 18 ≤ q ∧
    SlotModel.Selected w e i f ∧ SlotModel.Kept c f ∧ SlotModel.DataKept c f ∧
    ∃ y, (SlotModel.SysTransition.AtSchedule y ∧
      y.ram = memStore c.cpu.external (SlotModel.SysTransition.raxCell i) (0 : Addr)) ∧
      Matches y (view f)

end Kernel.Proofs.Direct.RunGuardCold.SysArch
