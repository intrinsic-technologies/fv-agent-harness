import Kernel.Proofs.ColdGuardSlotCell
import Kernel.Proofs.SlotLinks

namespace Kernel.Proofs.Direct.ColdGuard.SlotInit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.SlotInit hiding leaf switch large links
open NicExec (GuardCert)
open SlotMap (table cell link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {k : Nat} {s : Fin 16} {x y : View}

theorem leaf (hk : k < 32) (h : Leaf s x k y) : GuardCert 7 y (Leaf s x (k+1)) := by
  have pc : y.pc = 0x2051c0 := h.pc.trans (by simp [leafPc,Nat.ne_of_lt hk])
  have put := h.written.write 2 (by decide) ⟨k,by omega⟩ (link s (3+k))
  rw [leaf_step s hk] at put
  apply GuardCert.atPc pc
  guard_step ip2051c0 with []
  guard_step ip2051c3 with [h.ptr,h.addr,h.index,scaled]
  refine writeCell ip2051c7 s 2 (by decide) ⟨k,by omega⟩ rfl ?_ ?_
  · direct_wide
    simp [h.addr,h.index,scaled,cell]
  direct_wide
  guard_step ip2051cb with [h.index,bump_next]
  guard_step ip2051ce with [h.ptr,table_next]
  guard_step ip2051d5 with []
  refine GuardCert.jcc ip2051d9 0x2051c0 0x2051db (by decide +kernel) (by decide)
    (by decide) rfl ?_
  direct_normalize
  apply GuardCert.done
  refine ⟨⟨?_,h.keep.trans ?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · simp [h.stack]
  · slot_keeps
  · obtain ⟨_,he⟩ := h.flags
    simp only [he,Form.overwrite]
    exact ⟨_,rfl⟩
  · exact put
  · exact bump_branch (limit := 32) (k+1) hk (by decide) 0x2051c0 0x2051db
  · simp [h.dir]
  · simp [h.addr]
  · simp [Nat.add_assoc]
  · simp [h.base]
  · simp

theorem switch (h : Leaf s x 32 y) : GuardCert 3 y (Huge s x 0) := by
  have pc : y.pc = 0x2051db := h.pc
  apply GuardCert.atPc pc
  guard_step ip2051db with [h.base]
  guard_step ip2051e2 with []
  guard_step ip2051e4 with []
  apply GuardCert.done
  refine ⟨⟨?_,h.keep.trans ?_,?_,?_⟩,rfl,?_,?_,?_,by intro eq; contradiction⟩
  · simp [h.stack]
  · slot_keeps
  · obtain ⟨_,he⟩ := h.flags
    simp only [he,Form.overwrite]
    exact ⟨_,rfl⟩
  · rw [huge_zero]; exact h.written
  · simp [h.dir]
  · simp [bump]
  · simp [table]

theorem large (hk : k < 32) (h : Huge s x k y) : GuardCert 7 y (Huge s x (k+1)) := by
  have pc : y.pc = 0x2051f0 := h.pc.trans (by simp [hugePc,Nat.ne_of_lt hk])
  have put := h.written.write 1 (by decide) ⟨8+k,by omega⟩ (link s (35+k))
  rw [huge_step s hk] at put
  obtain ⟨_,he⟩ := h.flags
  apply GuardCert.atPc pc
  guard_step ip2051f0 with []
  guard_step ip2051f3 with [h.ptr,h.dir,h.index,scaled]
  refine writeCell ip2051f7 s 1 (by decide) ⟨8+k,by omega⟩ rfl ?_ ?_
  · direct_wide
    simp [h.dir,h.index,scaled,bias,cell]
  direct_wide
  guard_step ip2051fc with [h.index,bump_next]
  guard_step ip2051ff with [h.ptr,table_next]
  guard_step ip205206 with []
  refine GuardCert.jcc ip20520a 0x2051f0 0x20520c (by decide +kernel) (by decide)
    (by decide) rfl ?_
  direct_normalize
  apply GuardCert.done
  refine ⟨⟨?_,h.keep.trans ?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · simp [h.stack]
  · slot_keeps
  · simp only [he,Form.overwrite]
    exact ⟨_,rfl⟩
  · exact put
  · exact bump_branch (limit := 32) (k+1) hk (by decide) 0x2051f0 0x20520c
  · simp [h.dir]
  · simp
  · simp [Nat.add_assoc]
  · intro eq
    simp [eq,he,Form.overwrite,bump]

theorem links (h : Leaf s x 0 y) : GuardCert (7*32+ (3+7*32)) y (Huge s x 32) :=
  (GuardCert.iterate (Leaf s x) (fun lt => leaf lt) 32 rfl h).bind fun _ t =>
    (switch t).bind fun _ u => GuardCert.iterate (Huge s x) (fun lt => large lt) 32 rfl u

end Kernel.Proofs.Direct.ColdGuard.SlotInit
