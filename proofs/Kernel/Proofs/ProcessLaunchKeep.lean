import Kernel.Proofs.ProcessLaunchImage
import Kernel.Proofs.RoleLoaderServiceEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessLaunch
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.PageTable Kernel.Spec.Elf
open ProcRecovery UserMap RoleLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {i : Fin 16} {m n : Ram} {b : ByteArray} {x y z t : View}
  {w : InitialWorld} {r : Role}

structure KeptImage (m : Ram) (i : Fin 16) (b : ByteArray) : Prop where
  valid : ValidUserElf b
  tree : UserState.Tree m i
  pages : ExactPages m i b
  loaded : ProcessView.Loaded m i b

theorem keptImage (h : RetainedElf w r x y) (headers : Headers y.ram 0x123ff50 (r.bytes w))
    (out : Load.BootPost r.slot 0x123fef0 0x123ff50 y z)
    (post : Load.AfterStack w r x z t) (bytes : LastBytes z.ram r.slot (r.bytes w)) :
    KeptImage t.ram r.slot (r.bytes w) := by
  obtain ⟨_,ready⟩ := h.ready
  exact ⟨headers.valid,post.tree,afterStack post.kept post.mapped.pages
    (segmentPages headers ready.caller (installed h) out) out.space.tree,
    roleLoaded h headers out post bytes⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem KeptImage.frame (h : KeptImage m i b) (f : Frame (ProgramKeep i) m n) :
    KeptImage n i b := by
  have tables : Frame (SlotInit.pages i) m n := f.mono fun _ hp => .inl hp
  have other := h.tree.frame tables
  refine ⟨h.valid,other,?_,?_⟩
  · intro va sm
    exact ⟨fun yes => (h.pages va sm).mp (yes.frame sm (fun p hp => (tables p hp).symm)),
      fun yes => ((h.pages va sm).mpr yes).frame sm tables⟩
  · intro j hj a hit last
    obtain ⟨lo,hi⟩ := limits h.valid hj hit
    let va := bump a
    have eq : va.toNat = a := addr_nat (by omega)
    have small : Small va := by unfold Small; omega
    obtain ⟨wr,p,addr,rd⟩ := h.loaded j hj a hit last
    rw [← eq] at addr
    have area : Inside (SlotInit.pages i) (pte i va) 8 :=
      SlotInit.cell_inside i (p := 3+(dir va).val) (by have := small.dir_lt; omega) (idx va)
    have tr : translatePA n i va = translatePA m i va := by
      rw [translatePA,translatePA,ite_eq_left small,ite_eq_left small,tables.load (n := 64) area]
    have keep : ProgramData i p := by
      have := small_byte_nat h.tree small addr
      unfold ProgramData Window
      omega
    refine ⟨wr,p,?_,(f p (.inr keep)).trans rd⟩
    rw [← eq,translate_iff other,tr]
    exact (translate_iff h.tree).mp addr

end Kernel.Proofs.Direct.ProcessLaunch
