import Kernel.Proofs.PrepCertEntryMemory
import Kernel.Proofs.PrepMemoryArray

namespace Kernel.Proofs.Direct.PrepCert.ScanSetup
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot PrepMemory PrepMap
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Entry (w : InitialWorld) (l : Loader) (e : PlatformEnv) (x : View) : Prop where
  pc : x.pc = 0x20a984
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  count : x.regs[12] = bump l.sources.length
  len : x.regs[14] = bump l.command.size
  info : x.regs[15] = l.info
  bank : PrepCert.Entry.Bank x.ram
  valid : l.Valid w e x.ram
  infoSpan : Stored x.ram 0x123ff30 ⟨l.info,52⟩
  mapSpan : Stored x.ram 0x123ff38 ⟨l.map,24*l.entries.length⟩
  modsSpan : Stored x.ram 0x123ff40 ⟨l.mods,16*l.sources.length⟩
  cmd : memLoad x.ram 0x123ff48 32 = l.cmd.setWidth 32

structure Post (w : InitialWorld) (l : Loader) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x20a9f1
  sp : y.regs[4] = 0x123fef0
  bp : y.regs[5] = 0x123fff0
  cx : y.regs[1] = l.mods
  dx : y.regs[2] = bump (8*l.sources.length)
  r12 : y.regs[12] = 0
  r15 : y.regs[15] = 0
  si : y.regs[6] = 0x1000
  scanned : Scanned w l 0 y.ram
  count : memLoad y.ram 0x123ffb0 64 = bump l.sources.length
  mods : memLoad y.ram 0x123ffb8 64 = l.mods
  bytes : memLoad y.ram 0x123ffc0 64 = bump (8*l.sources.length)
  frame : Frame (Outside 0x123ff30 0x123ffc8) m y.ram

def command (l : Loader) (m : Ram) :=
  memStore m 0x123ff4c (spanHi ⟨l.cmd,l.command.size+1⟩)

def sized (l : Loader) (m : Ram) :=
  let m := memStore (command l m) 0x123ff88 (0#64)
  let m := memStore m 0x123ff80 (0#64)
  memStore m 0x123ffb0 (bump l.sources.length)

def saved (l : Loader) (m : Ram) :=
  let m := memStore (sized l m) 0x123ffb8 l.mods
  memStore m 0x123ffc0 (bump (8*l.sources.length))

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m r : Ram} {a : Addr}
variable {x : View} {j : Nat}

theorem endpoint (l : Loader) :
    l.cmd.setWidth 32 + (bump l.command.size).setWidth 32 + 1#32 =
      spanHi ⟨l.cmd,l.command.size+1⟩ := by
  have narrow : (bump l.command.size).setWidth 32 = BitVec.ofNat 32 l.command.size := by
    apply BitVec.eq_of_toNat_eq
    rw [bump,BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  rw [narrow,BitVec.add_assoc,BitVec.add_comm,← BitVec.ofNat_add]
  rfl

theorem write_frame {k : Nat} {v : BitVec k} (lo : 0x123ff4c ≤ a.toNat)
    (hi : a.toNat+k/8 ≤ 0x123ffc8) (prior : Frame (Outside 0x123ff4c 0x123ffc8) m r) :
    Frame (Outside 0x123ff4c 0x123ffc8) m (memStore r a v) := by
  refine Frame.afterWrite _ _ _ prior (by omega) ?_
  intro p hp lower upper
  unfold Outside at hp
  omega

theorem saved_frame (l : Loader) (m : Ram) :
    Frame (Outside 0x123ff4c 0x123ffc8) m (saved l m) := by
  simp only [saved,sized,command]
  iterate 6 refine write_frame (by decide) (by decide) ?_
  exact .refl _

theorem saved_prior (l : Loader) (m : Ram)
    (lo : 0x123ff30 ≤ a.toNat) (hi : a.toNat+4 ≤ 0x123ff4c) :
    memLoad (saved l m) a 32 = memLoad m a 32 := by
  apply (saved_frame l m).load
  refine ⟨by omega,by omega,?_⟩
  intro p _ upper
  exact .inl (by omega)

theorem saved_spans (h : Entry w l e x) (hj : j < 4) :
    Stored (saved l x.ram) (spanAddr j) (stackSpan l w j) := by
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [stack_info]
    change Stored _ 0x123ff30 _
    constructor <;> rw [saved_prior] <;> first | decide | exact h.infoSpan.lo | exact h.infoSpan.hi
  · rw [stack_map h.valid]
    change Stored _ 0x123ff38 _
    constructor <;> rw [saved_prior] <;> first | decide | exact h.mapSpan.lo | exact h.mapSpan.hi
  · rw [stack_mods h.valid]
    change Stored _ 0x123ff40 _
    constructor <;> rw [saved_prior] <;> first | decide | exact h.modsSpan.lo | exact h.modsSpan.hi
  · rw [stack_cmd]
    change Stored _ 0x123ff48 _
    constructor
    · rw [saved_prior] <;> first | decide | exact h.cmd
    · change memLoad _ 0x123ff4c 32 = _
      direct_readback [saved,sized,command]

theorem saved_lengths (l : Loader) (m : Ram) (hj : j < 4) :
    memLoad (saved l m) (sizeAddr j) 32 = 0 := by
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · change memLoad _ 0x123ff80 32 = _
    direct_readback [saved,sized]
    exact (zero_pair _ 0x123ff80).lo
  · change memLoad _ 0x123ff84 32 = _
    direct_readback [saved,sized]
    exact (zero_pair _ 0x123ff80).hi
  · change memLoad _ 0x123ff88 32 = _
    direct_readback [saved,sized]
    exact (zero_pair _ 0x123ff88).lo
  · change memLoad _ 0x123ff8c 32 = _
    direct_readback [saved,sized]
    exact (zero_pair _ 0x123ff88).hi

theorem scanned (h : Entry w l e x) : Scanned w l 0 (saved l x.ram) := by
  refine ⟨fun _ hj => saved_spans h hj,fun j hj => ?_⟩
  rw [ite_eq_right (Nat.not_lt_zero _)]
  exact saved_lengths _ _ hj

theorem saved_args (l : Loader) (m : Ram) :
    memLoad (saved l m) 0x123ffb0 64 = bump l.sources.length ∧
    memLoad (saved l m) 0x123ffb8 64 = l.mods ∧
    memLoad (saved l m) 0x123ffc0 64 = bump (8*l.sources.length) := by
  direct_readback [saved,sized]

end Kernel.Proofs.Direct.PrepCert.ScanSetup
