import Kernel.Proofs.ProcessLaunchSegments

namespace Kernel.Proofs.Direct.ProcessLaunch
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Elf
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader
open ProcRecovery RoleLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m t : Ram} {b : ByteArray} {info : Addr} {x y z : View}
  {w : InitialWorld} {r : Role}

theorem tableKeep (valid : ValidUserElf b) (tab : TableBytes m b)
    (f : Frame scratch m t) : TableBytes t b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,bound,_⟩ := valid
  intro i hi
  have addr : (elfPhdrsAddr + BitVec.ofNat 64 i).toNat = 0x6295c0 + i :=
    addr_sum elfPhdrsAddr _ (by change 0x6295c0 + i < 2^64; omega)
  have ok := f (elfPhdrsAddr + BitVec.ofNat 64 i) (by unfold scratch Window; omega)
  change peek t _ = _
  rw [ok]
  exact tab i hi

theorem Headers.keep (h : Headers m info b) (f : Frame scratch m t)
    (g : Frame (Window info.toNat 20) m t) (area : Inside Inputs info 20) :
    Headers t info b := by
  have region : Inside (Window info.toNat 20) info 20 :=
    ⟨area.1,area.2.1,fun _ lo hi => ⟨lo,hi⟩⟩
  have count : memLoad t (info+16) 32 = memLoad m (info+16) 32 :=
    g.load (n := 32) (region.sub 16 4 (by decide))
  refine ⟨h.valid,?_,tableKeep h.valid h.table f⟩
  rw [Load.headerCount,count]
  exact h.count

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem Headers.ready (h : Headers x.ram 0x123ff50 (r.bytes w)) (ready : LoadReady w r x y) :
    Headers y.ram 0x123ff50 (r.bytes w) := by
  refine h.keep ?_ (ready.frame.mono fun _ hp => .inr (.inr hp)) ready.caller.header
  obtain ⟨_,setup,call⟩ := ready.calls
  refine (setup.frame.mono ?_).trans (call.frame.mono ?_)
  · intro p hp
    unfold scratch Window at hp
    unfold ExecKeep ArgCopyKeep Window
    omega
  · intro p hp
    have := UserMap.count_nat r.slot
    have := (SlotInit.bounds r.slot 3 (by decide)).1
    unfold scratch Window at hp
    unfold OutsideUnmap UserMap.leaves Window
    simp only [BitVec.reduceToNat]
    omega

end Kernel.Proofs.Direct.ProcessLaunch
