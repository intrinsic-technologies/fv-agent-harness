import Kernel.Proofs.BootImage
import Kernel.Proofs.BootPairReset

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepJoin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {m : Ram} {s : GrubBoot.State} {p : Addr}
variable {e : PlatformEnv} {b : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem backing_value (w : InitialWorld) {r : PhysRange} (bound : r.base.toNat + r.size ≤ 2^64)
    (haveByte : r.contains p ∨ peek m p = some (w.bootHandoff.byte p)) :
    peek (backing w r m) p = some (w.bootHandoff.byte p) := by
  have putEq : backing w r m =
      put m r.base.toNat r.size (fun i => w.bootHandoff.byte (r.base + BitVec.ofNat 64 i)) := by
    unfold backing put
    rw [BitVec.ofNat_toNat]
    rfl
  rw [putEq,peek_put _ _ _ _ _ bound]
  split
  · rename_i inside
    have pos : r.base + BitVec.ofNat 64 (p.toNat - r.base.toNat) = p := by
      apply BitVec.eq_of_toNat_eq
      rw [addr_sum _ _ (by omega)]
      omega
    rw [pos]
  · rename_i out
    exact haveByte.resolve_left out

omit [Kernel.Proofs.NetworkConfig] in
private theorem slots_value (w : InitialWorld) (is : List (Fin 16))
    (haveByte : (∃ i ∈ is, (c6iMetalLayout.slotRange i).contains p) ∨
      peek m p = some (w.bootHandoff.byte p)) :
    peek (is.foldl (fun acc i => backing w (c6iMetalLayout.slotRange i) acc) m) p =
      some (w.bootHandoff.byte p) := by
  induction is generalizing m with
  | nil =>
    rcases haveByte with ⟨_,bad,_⟩ | ok
    · contradiction
    · exact ok
  | cons i is ih =>
    have bound := (c6iMetalLayout_slotBounds i).2.1
    apply ih
    rcases haveByte with ⟨j,hj,hit⟩ | old
    · rcases List.mem_cons.mp hj with rfl | later
      · exact .inr (backing_value _ (Nat.le_trans bound (by decide)) (.inl hit))
      · exact .inl ⟨j,later,hit⟩
    · exact .inr (backing_value _ (Nat.le_trans bound (by decide)) (.inr old))

omit [Kernel.Proofs.NetworkConfig] in
theorem handoff_value (hw : valid w) (decl : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) (ram : ¬ MmioMemory w p) :
    peek (handoffRam w) p = some (w.bootHandoff.byte p) := by
  unfold handoffRam
  rw [hw.1.layoutIsC6iMetal]
  apply slots_value
  by_cases hit : ∃ i, (c6iMetalLayout.slotRange i).contains p
  · obtain ⟨i,hi⟩ := hit
    exact .inl ⟨i,by simp,hi⟩
  right
  apply backing_value _ (by decide)
  rcases decl with code | boot | pages | pool | slot | (dma | bar) | uart
  · exact .inr (backing_value _ (by decide) (.inr (backing_value _ (by decide)
      (.inr (backing_value _ (by decide) (.inr (backing_value _ (by decide) (.inl code))))))))
  · exact .inr (backing_value _ (by decide) (.inr (backing_value _ (by decide)
      (.inr (backing_value _ (by decide) (.inl boot))))))
  · exact .inr (backing_value _ (by decide) (.inl pages))
  · exact .inl pool
  · exact (hit slot).elim
  · exact .inr (backing_value _ (by decide) (.inr (backing_value _ (by decide) (.inl dma))))
  · exact (ram (.inl bar)).elim
  · exact (ram (.inr uart)).elim

omit [Kernel.Proofs.NetworkConfig] in
theorem reset_value (hw : valid w) {d : BootNic}
    (hd : bootNic w.layout w.deviceMac w.nicMmioBase (handoffRam w) = some d)
    (decl : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) (ram : ¬ MmioMemory w p) :
    peek d.ram p = some (w.bootHandoff.byte p) :=
  (BootPair.reset_frame hw hd p ram).trans (handoff_value hw decl ram)

omit [Kernel.Proofs.NetworkConfig] in
theorem retained_value (w : InitialWorld) (m : Ram) (s : GrubBoot.State) (p : Addr)
    (kept : retainedByte p = true)
    (old : ¬ (0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000) →
      peek s.cpu.external p = peek m p)
    (present : (peek s.cpu.external p).isSome) :
    some ((entryWorld w m s).bootHandoff.byte p) = peek s.cpu.external p := by
  change some (if retainedByte p then
      (if 0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000 then ramReadByte s.cpu.external p
       else ramReadByte m p) else 0) = _
  rw [ite_eq_left kept]
  have same : some ((peek s.cpu.external p).getD 0) = peek s.cpu.external p := by
    cases typed : peek s.cpu.external p with
    | none => rw [typed] at present; contradiction
    | some v => rfl
  split
  · exact same
  · rename_i outside
    change some ((peek m p).getD 0) = _
    rw [← old outside]
    exact same

theorem retained_agree (hb : Booted pin (entryWorld w m s) e b)
    (decl : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) (ram : ¬ MmioMemory w p)
    (kept : retainedByte p = true)
    (spare : Kept p ∧ OutPT p ∧ (p.toNat < 0x100000000 ∨ 0x100801000 ≤ p.toNat))
    (outside : ¬ (inText p ∨ inRO p ∨ inData p ∨ inBSS p))
    (old : ¬ (0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000) →
      peek s.cpu.external p = peek m p)
    (present : (peek s.cpu.external p).isSome) :
    peek s.cpu.external p = peek b.cpu.external p := by
  obtain ⟨d,hd,_,image⟩ := (entry hb).memory
  rw [image,install_keeps hb.1 e d.ram p spare,loaded_frame _ p outside,
    reset_value hb.1 hd decl ram,retained_value w m s p kept old present]

end Kernel.Proofs.Direct.PrepJoin
