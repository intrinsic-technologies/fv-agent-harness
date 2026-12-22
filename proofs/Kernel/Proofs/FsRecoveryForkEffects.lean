import Kernel.Proofs.FsRecoveryForkTables
import Kernel.Proofs.KernelObjects.Ramfs.Invariants

namespace Kernel.Proofs.Direct.FsRecovery.Fork
open X86.Machine X86Proofs X86Proofs.Refine
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.SymbolRegions Kernel.Proofs.KernelObjects Kernel.Proofs.KernelObjects.FdPipe FsRun

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {m : Ram} {p c : Fin 16} {bp : Addr}

def stack (m : Ram) (bp : Addr) : Ram := memStore m 0x123fee0 bp

def output (m : Ram) (bp : Addr) (p c : Fin 16) : Ram := forkPrefix (stack m bp) p c 32

def Fixed (c : Fin 16) (a : Addr) : Prop :=
  ForkFixed c a ∧ (a.toNat < 0x123fee0 ∨ 0x123fee8 ≤ a.toNat)

theorem stack_frame (m : Ram) (bp : Addr) :
    Frame (fun a => a.toNat < 0x123fee0 ∨ 0x123fee8 ≤ a.toNat) m (stack m bp) := by
  apply BootPT.store_frame
  exact ⟨by decide, fun _ h => h⟩

theorem stack_entry (m : Ram) (bp : Addr) (i : Fin 16) (fd : Fin 32) :
    entry (stack m bp) i fd = entry m i fd := by
  unfold stack entry
  apply read_past
  rw [Separate, descriptor_nat]
  change 0x123fee0 + 4*2 ≤ 2^64 ∧ _ ∧
    (0x123fee0 + 8 ≤ _ ∨ _ ≤ 0x123fee0)
  omega

theorem stack_balanced (bal : Balanced m) (bp : Addr) : Balanced (stack m bp) := by
  apply bal.frame
  · intro i d
    exact (same_entry (stack_entry m bp i d)).1.symm
  · intro j
    apply UInt32.toBitVec_inj.mp
    rw [← reference_read, ← reference_read]
    symm
    apply read_past
    rw [Separate, reference_nat j.isLt]
    change 0x123fee0 + 8 ≤ 2^64 ∧ _ ∧ (0x123fee0 + 8 ≤ _ ∨ _ ≤ 0x123fee0)
    omega

theorem stack_bound (bound : Bounded m p) (bp : Addr) : Bounded (stack m bp) p := by
  intro d
  rw [stack_entry]
  exact bound d

theorem stack_empty (empty : ∀ d, (ramReadU16 m (fdAddr lm c d)).toNat = 0) (bp : Addr) :
    ∀ d, (ramReadU16 (stack m bp) (fdAddr lm c d)).toNat = 0 := by
  intro d
  rw [(same_entry (stack_entry m bp c d)).1, empty]

theorem stack_tables (tables : FdTables m) (bp : Addr) : FdTables (stack m bp) := by
  apply FdTables.stable _ tables
  have bound : ∀ r ∈ fdInvSupport, r.start + r.size ≤ 0x222ae0 := by decide +kernel
  intro r hr j hj
  have := bound r hr
  symm
  apply stack_frame m bp
  rw [addr_nat (by omega)]
  exact .inl (by omega)

theorem output_tables (diff : p ≠ c) (empty : ∀ d, (ramReadU16 m (fdAddr lm c d)).toNat = 0)
    (bal : Balanced m) (tables : FdTables m) (bp : Addr) :
    Balanced (output m bp p c) ∧ FdTables (output m bp p c) := by
  have b := stack_bound (bounded_of_tables tables p) bp
  have a := stack_balanced bal bp
  have e := stack_empty empty bp
  exact ⟨fork_balanced diff b e a 32 (by decide),
    (fork_tables diff b e a 32 (by decide)).1 (stack_tables tables bp)⟩

theorem output_frame (diff : p ≠ c) (bound : Bounded m p) (bp : Addr) :
    Frame (Fixed c) m (output m bp p c) := by
  apply Frame.trans ((stack_frame m bp).mono (fun _ h => h.2))
  exact (fork_copy diff (stack_bound bound bp)).1.mono (fun _ h => h.1)

theorem output_entries (diff : p ≠ c) (bound : Bounded m p) (bp : Addr)
    (i : Fin 16) (d : Fin 32) :
    entry (output m bp p c) i d =
      if i = c then inherited (entry m p d) else entry m i d := by
  unfold output
  rw [(fork_prefix diff (stack_bound bound bp) 32 (by decide)).2, stack_entry, stack_entry]
  simp [d.isLt]

theorem output_proc (diff : p ≠ c) (bound : Bounded m p) (bp : Addr) :
    Frame (fun a => ∃ i : Fin 16, Window (0x20d210 + 912*i.val) 776 a) m
      (output m bp p c) := by
  apply (output_frame diff bound bp).mono
  rintro a ⟨i,ha⟩
  unfold Window at ha
  exact ⟨⟨by omega, fun _ _ => .inl (by omega)⟩, .inl (by omega)⟩

theorem output_ramfs (diff : p ≠ c) (bound : Bounded m p) (bp : Addr) :
    AgreeOn ramfsInvSupport m (output m bp p c) := by
  have bounds : ∀ r ∈ ramfsInvSupport, 0x222ae0 ≤ r.start ∧ r.start + r.size ≤ 0x629300 :=
    by decide +kernel
  intro r hr j hj
  have := bounds r hr
  symm
  apply output_frame diff bound bp
  exact ⟨fixed_high _ (by rw [addr_nat (by omega)]; omega),
    .inl (by rw [addr_nat (by omega)]; omega)⟩

theorem output_secret {nk : Nat} {ksz : Addr} (diff : p ≠ c) (bound : Bounded m p)
    (bp : Addr) (secret : Ramfs.SecretInv nk ksz m) :
    Ramfs.SecretInv nk ksz (output m bp p c) := by
  have agree := output_ramfs diff bound bp
  refine secret.of_agree (.of_agreeOn agree (by simp [ramfsInvSupport])) ?_ ?_
  · intro b hb
    have bounds := Ramfs.bitmapAddr_bounds (show b/64 < 0x40000 by
      have := secret.key_blocks
      omega)
    apply Ramfs.agreeOn_load agree (r := blkBitmapRegion) (by simp [ramfsInvSupport])
    · exact bounds.1
    · exact bounds.2
  · intro j hj
    have field (off : Nat) (lo : 4 ≤ off) (hi : off + 4 ≤ 24) :
        memLoad (output m bp p c) (Ramfs.ofileAddr j + BitVec.ofNat 64 off) 32 =
          memLoad m (Ramfs.ofileAddr j + BitVec.ofNat 64 off) 32 := by
      apply (output_frame diff bound bp).load
      unfold Inside Ramfs.ofileAddr
      rw [← BitVec.ofNat_add,addr_nat (by omega)]
      refine ⟨by omega,by omega,fun x hx hy => ?_⟩
      exact ⟨⟨.inr (by omega),fun k _ => by omega⟩,.inl (by omega)⟩
    exact ⟨(field 4 (by decide) (by decide)).symm, (field 8 (by decide) (by decide)).symm⟩

end Kernel.Proofs.Direct.FsRecovery.Fork
