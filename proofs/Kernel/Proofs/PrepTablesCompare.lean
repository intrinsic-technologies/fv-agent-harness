import Kernel.Proofs.PrepTablesModel
import Kernel.Proofs.PrepTablesMemory
import Kernel.Proofs.PrepRamBacking
import Kernel.Proofs.Certificate
import Kernel.Proofs.PrepJoinPages

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepTables
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open PrepJoin

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {e tail : PlatformEnv} {model : PlatformState}
variable {l : Loader} {cpu : X86.State Ram} {s : GrubBoot.State}

omit [Kernel.Proofs.NetworkConfig] in
private theorem template (i : Fin 8) (other : i.val ≠ 6) (j : Fin 8) :
    pinnedByte (0xd240+(8*i.val+j.val)) = octet (gdtTable.word i.val) j.val := by
  revert i
  revert j
  decide +kernel

private theorem copied (m : Ram) (h : Immutable m) :
    gdtTable.Holds (markBusy (ramWriteBytes m 0x1200000 (ramReadBytes m 0x20c240 64))) := by
  intro i hi
  change i < 8 at hi
  by_cases tr : i = 6
  · subst i
    exact busy_word _
  let b := ramReadBytes m 0x20c240 64
  have len : b.size = 64 := LoaderSpan.read_size _ _ _
  have bytes := LoaderSpan.written m 0x1200000 b (by rw [len]; decide)
  have read : ramReadBytes m 0x20c240 b.size = b := by rw [len]
  intro j hj
  change peek (markBusy (ramWriteBytes m 0x1200000 b))
    (0x1200000#64 + BitVec.ofNat 64 (8*i) + BitVec.ofNat 64 j) = _
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have idx : 8*i+j < b.size := by omega
  have val := LoaderSpan.read_get read _ idx
  have src := peek_window (r := m) (a := 0x20c240) (n := 64) (by decide) (by decide)
    (fun p lo high => h p (.inr (by unfold inRO; omega))) (8*i+j) (by omega)
  change (peek m (0x20c240#64 + BitVec.ofNat 64 (8*i+j))).getD 0 = _ at val
  have out : Outside 0x1200030 0x1200038 (0x1200000#64 + BitVec.ofNat 64 (8*i+j)) := by
    unfold Outside
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  rw [busy_frame _ _ out]
  refine (bytes.byte _ idx).trans ?_
  rw [← val,src,ofFile_fixed (0xd240 + (8*i+j)) (by unfold configurable filterOffset; omega)]
  exact congrArg some (template ⟨i,hi⟩ tr ⟨j,hj⟩)

private theorem early (m : Ram) :
    Frame gdtTable.region.contains m (earlyIdt pin m) := by
  unfold earlyIdt
  dsimp only
  apply Frame.add32 ⟨by decide,fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide))⟩
  apply Frame.add16 ⟨by decide,fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide))⟩
  iterate 2 apply Frame.add64 ⟨by decide,fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide))⟩
  exact Frame.zeros _ ⟨by decide,fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide))⟩

theorem long_gdt (long : LongEntry pin l e cpu) : gdtTable.Holds (markBusy cpu.external) := by
  obtain ⟨raw,out,_,_,_,load,eq⟩ := long
  change Elf.loadElf64 image c6iMetalLayout.kernelCode raw =
    some (out,KernelLinkMap.pinned.elfEntryPc) at load
  rw [load_selected] at load
  have matchImage := congrArg (fun x : Ram × Addr => x.1) (Option.some.inj load)
  change loaded raw = out at matchImage
  subst out
  let r := ramWriteU32 (ramWriteU32 (loaded raw) Kernel.Spec.PinnedKernel.pinnedKernel.bootMbMagicAddr 0x2badb002)
    Kernel.Spec.PinnedKernel.pinnedKernel.bootMbInfoAddr l.info.toNat.toUInt32
  have im : Immutable r := by
    apply (loaded_immutable raw).frame
    apply Frame.add32
    · refine ⟨by decide,?_⟩
      intro p hp
      unfold imm inText inRO at hp
      exact .inl (show p.toNat < 0x20d20c by omega)
    apply Frame.u32
    refine ⟨by decide,?_⟩
    intro p hp
    unfold imm inText inRO at hp
    exact .inl (show p.toNat < 0x20d208 by omega)
  apply (copied r im).frame (by decide)
  apply Frame.storeBoth
  rw [congrArg (fun a : X86.State Ram => a.external) eq]
  refine Frame.trans ?_ (early _)
  refine Frame.trans ?_ ((paging_frame _).mono fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide)))
  exact Frame.zero_range _ _ ⟨by decide,fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide))⟩

theorem gdt_frame (long : LongEntry pin l e cpu)
    (kept : Frame (Window 0x1200000 4096) (markBusy cpu.external) s.cpu.external)
    (hb : Booted pin (entryWorld w cpu.external s) tail model) :
    Frame (Window 0x1200000 4096) model.cpu.external s.cpu.external := by
  obtain ⟨d,hd,_,image⟩ := (entry hb).memory
  intro p hp
  rw [image,model_gdt hb.1 tail d.ram p hp]
  by_cases pad : 0x1200040 ≤ p.toNat
  · have span : 0x1200040 ≤ p.toNat ∧ p.toNat < 0x1201000 := ⟨pad,hp.2⟩
    have old : peek s.cpu.external p = peek cpu.external p :=
      (kept p hp).trans (busy_frame _ _ (.inr (by omega)))
    have present : (peek s.cpu.external p).isSome := by
      rw [old]
      exact (PrepRam.long_backing long).1 p
        ⟨show 0x100000 ≤ p.toNat by omega,show p.toNat < 0x40000000 by omega⟩
    have retain : retainedByte p = true := by
      simp only [retainedByte,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      omega
    have apart : ¬ MmioMemory (entryWorld w cpu.external s) p := by
      unfold MmioMemory
      rw [nic_addr hb.1]
      change ¬ ((0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) ∨
                (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000))
      omega
    have decl : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel (entryWorld w cpu.external s) p :=
      .inr (.inl ⟨show 0x1200000 ≤ p.toNat by omega,show p.toNat < 0x1600000 by omega⟩)
    rw [model_padding _ p ⟨pad,hp.2⟩,
      loaded_frame _ p (by unfold inText inRO inData inBSS; omega),
      reset_value hb.1 hd decl apart]
    exact (retained_value w cpu.external s p retain (fun _ => old) present).symm
  rw [kept p hp]
  exact table_byte (t := gdtTable) (by decide) (long_gdt long)
    (Table.install_holds _ (by decide)) ⟨hp.1,Nat.lt_of_not_ge pad⟩

end Kernel.Proofs.Direct.PrepTables
