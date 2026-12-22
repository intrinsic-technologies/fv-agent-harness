import Kernel.Proofs.NicAdminGetcwdNoEntAnswer
import Kernel.Proofs.AssemblySliceLater
import Kernel.Proofs.FamilyFilesDenied

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {s : TraceStates}
    {b a : PlatformState} {i : Fin 16} {j k : Nat} {ip : Addr} {x y z u : View}

theorem routedFile {r land : Addr} {cost : Nat} (o : SysTransition.Origin s j i ip x)
    (nr : regRax (s j).cpu = r) (valid : r.toNat < 36) (ordinary : r ≠ 19)
    (route : SysTransition.History.Safe.Route 0x2082af land r cost)
    (tail : SysTransition.History.Safe.TailCall land (SysTransition.handler r.toNat)) :
    Proof (162 + ((9 + cost) + 2)) x (fun u =>
      ∃ y, SysTransition.Fresh i x y ∧ SysTransition.Handler y (regRax (s j).cpu).toNat 0x200cae u) := by
  apply AvoidCert.bind (SysTransition.History.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1.trans nr
  have route' : SysTransition.History.Safe.Route 0x2082af land (SysTransition.number y) cost :=
    num.symm ▸ route
  apply AvoidCert.bind (SysTransition.History.Safe.select f.toCaller (by rw [num]; omega) route')
  intro z h
  apply (tail h.pc (h.toArgs.toHeld.stack f.toCaller)).weaken
  rintro u ⟨pc,regs,mem,_⟩
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ h.toArgs.restored
  have sp := keep 4 (by decide) (by decide)
  have stable (t : Nat) (ht : t < 32) (other : t ∉ [4,5]) : u.regs[t] = z.regs[t] := by
    rw [regs]
    exact SysTransition.popped_keep z t ht other
  refine ⟨y,f,?_,?_,keep,mem.trans h.mem,?_⟩
  · rw [nr]
    exact pc
  · intro low
    refine ⟨keep 7 (by decide) (by decide),(stable 6 (by decide) (by decide)).trans h.toArgs.first,
      (stable 2 (by decide) (by decide)).trans h.toArgs.second,
      (stable 1 (by decide) (by decide)).trans h.toArgs.third,?_,sp,rfl⟩
    intro mm
    change SysTransition.number y = 19 at mm
    exact False.elim (ordinary (num.symm.trans mm))
  · rw [sp,mem,h.mem,f.toCaller.returnWord]

structure AllowedEntry (i : Fin 16) (u : View) : Prop where
  proc : u.regs[7] = entryAddr i
  sp : u.regs[4] = 0x123ff18
  ret : memLoad u.ram 0x123ff18 64 = 0x200cae
  cap : memLoad u.ram (fieldAddr i 708) 32 ≠ 0
  uid : memLoad u.ram (fieldAddr i 700) 32 ≠ 0
  cwd : (memLoad u.ram (fieldAddr i 724) 32).toNat < 256
  slot : i ≠ 0

theorem allowedEntry {nr : Nat}
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (ent : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y nr 0x200cae z)
    (mt : Matches z u) (cap : field (traceWith e sig b j) i lm.procFsCapOff ≠ 0) :
    AllowedEntry i u := by
  have sp : z.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans fresh.spAt
  have word := hd.word
  rw [sp] at word
  have eq (off : Nat) (lo : 688 ≤ off) (hi : off + 4 ≤ 912) :
      memLoad u.ram (fieldAddr i off) 32 =
        memLoad (traceWith e sig b j).cpu.external (fieldAddr i off) 32 := by
    have inp := SlotModel.ProcessRun.proc_input i (off := off) (n := 4) hi
    rw [mt.mem.load (n := 32) inp,hd.mem,
      fresh.afterPush.frame.load (n := 32) (SlotModel.ProcessRun.call_outside_field i lo hi)]
    exact ent.frame.load inp
  have roles := src.user.system.roles
  have live : Transport.live lm (traceWith e sig b j) i := .inl src.user.runnable
  refine ⟨by rw [mt.regs]; exact (hd.keep 7 (by decide) (by decide)).trans fresh.proc,
    by rw [mt.regs]; exact sp,(mt.mem.load (by direct_bounds)).trans word,?_,?_,?_,?_⟩
  · have same : memLoad u.ram (fieldAddr i 708) 32 =
        (field (traceWith e sig b j) i lm.procFsCapOff).toBitVec :=
      (eq 708 (by decide) (by decide)).trans (field_load _ i (off := 708) (by decide))
    exact fun zero => cap (UInt32.toBitVec_inj.mp (same.symm.trans zero))
  · rw [eq 700 (by decide) (by decide)]
    exact Direct.FsRun.live_uid roles live
  · rw [eq 724 (by decide) (by decide)]
    exact src.resources.cwd i live
  · intro zero
    exact cap (roles.restricted live (by rw [zero]; decide) (by rw [zero]; decide)).1

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
