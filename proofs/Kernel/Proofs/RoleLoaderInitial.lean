import Kernel.Proofs.RoleLoaderThree
import Kernel.Proofs.RegistryConsole

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Elf Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def InitialBytes (p : Addr) := 0x20d1f0 ≤ p.toNat ∧ p.toNat < 0x210b10

structure Initial (w : InitialWorld) (m : Ram) : Prop where
  roles : Registry.BootRoles m
  counters : Counters m 4
  context : ∀ r : Role, Context m r.slot (bump (elfEntry (r.bytes w))) 0x103feffc0
  brk : ∀ r : Role, UserAlloc.BrkBounds m r.slot

variable {w : InitialWorld} {m n : Ram} {x t : View} {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem Role.entry_bounds (r : Role) (hw : valid w) :
    0x100000000 ≤ elfEntry (r.bytes w) ∧ elfEntry (r.bytes w) < 0x102000000 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rows,⟨j,hj,load,lo,hi⟩⟩ := r.elf hw
  obtain ⟨_,_,_,base,_,top⟩ := (rows j hj).2.2 load
  exact ⟨Nat.le_trans base lo,Nat.lt_of_lt_of_le hi top⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Role.entryLow (r : Role) (hw : valid w) :
    (bump (elfEntry (r.bytes w))).toNat < 2^47 := by
  have hi := (r.entry_bounds hw).2
  rw [bump,addr_nat (by omega)]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ConsoleReady.initial (h : ConsoleReady w x t) : Initial w t.ram :=
  ⟨h.service.files.roles,h.counters,fun r => (h.ready r).context,fun r => (h.ready r).brk⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Initial.run (h : Initial w m) : memLoad m (ProcessRun.fieldAddr 0 688) 32 = 1 := by
  have read := field_read m 0 (off := 688) (by decide)
  rw [(h.roles.fields 0 (by decide)).state] at read
  exact read.symm

omit [Kernel.Proofs.NetworkConfig] in
theorem InitialBytes.stable (hw : valid w) (hp : InitialBytes p) : Resume.StableByte w p := by
  apply Inputs.stable hw
  unfold InitialBytes at hp
  by_cases old : p.toNat < 0x20d210
  · grind [Inputs,inData]
  · exact Inputs.bss (by unfold inBSS; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem InitialBytes.console (hw : valid w) (hp : InitialBytes p) : Registry.consoleKeep w p := by
  refine ⟨InitialBytes.stable hw hp,?_,?_,?_⟩
  · change ¬ (0xbc3ef0000 ≤ p.toNat ∧ p.toNat < 0xbc3ef1000)
    unfold InitialBytes at hp
    omega
  all_goals unfold InitialBytes at hp; unfold Window; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Initial.frame (h : Initial w m) (f : Frame InitialBytes m n) : Initial w n := by
  refine ⟨h.roles.frame (f.mono ?_),h.counters.frame (f.mono ?_),fun r =>
    (h.context r).frame (f.mono ?_),fun r => (h.brk r).frame (f.mono ?_)⟩
  · rintro a ⟨i,ha⟩
    unfold Window at ha
    unfold InitialBytes
    omega
  · intro a ha
    unfold Controls at ha
    unfold InitialBytes
    omega
  · intro a ha
    have := proc_nat r.slot
    unfold ContextRegion SavedRegion Window at ha
    unfold InitialBytes
    omega
  · intro a ha
    unfold UserAlloc.brkArea Window at ha
    unfold InitialBytes
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Initial.stable (h : Initial w m) (hw : valid w) (f : Frame (Resume.StableByte w) m n) :
    Initial w n :=
  h.frame (f.mono fun _ => InitialBytes.stable hw)

omit [Kernel.Proofs.NetworkConfig] in
theorem Initial.console (h : Initial w m) (hw : valid w) (f : Frame (Registry.consoleKeep w) m n) :
    Initial w n :=
  h.frame (f.mono fun _ => InitialBytes.console hw)

end Kernel.Proofs.Direct.RoleLoader
