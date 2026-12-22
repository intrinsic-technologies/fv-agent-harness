import Kernel.Proofs.UserAccessLinear
import Kernel.Proofs.PageAccess

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable [Bindings] {s : BusCpu} {l : Address_Translation}
  {access : Memory_Access_Type} {err : Fault}

set_option hygiene false in
local macro "split_setup" : tactic => `(tactic| (
  have pg : (X86.CR0.PG (exception := X86.Exception)).run s = (.ok (1#1),s) := by
    change (Except.ok (s.CR0.extractLsb' 31 1),s) = _
    rw [hc]; rfl
  have pe : (X86.CR0.PE (exception := X86.Exception)).run s = (.ok (1#1),s) := by
    change (Except.ok (s.CR0.extractLsb' 0 1),s) = _
    rw [hc]; rfl
  change (Translate_Linear_To_Physical l access).run s = _
  unfold Translate_Linear_To_Physical
  spec_bind_with pg
  spec_bind_with pe
  spec_bind_rfl!
  spec_bind_with hsplit))

theorem singleError (hc : s.CR0 = 0x80010033#64) (hn : 0 < l.num_bytes)
    (fit : (l.linear_address.toNat : Int) % 4096 + l.num_bytes ≤ 4096)
    (h : (Translate l access).run s = (.error err,s)) :
    (Translate_Linear_To_Physical.interpreted l access).run s = (.error err,s) := by
  have hsplit := isLinearAccessSplitAcross4KBPages_run_of_fits s l.linear_address l.num_bytes
    (Walk.supported hc) hn fit
  split_setup
  exact specM_bind_run_error _ _ h

theorem firstError (hc : s.CR0 = 0x80010033#64) (hn : 0 < l.num_bytes)
    (cross : 4096 < (l.linear_address.toNat : Int) % 4096 + l.num_bytes)
    (h : (Translate (firstPageAccess l) access).run s = (.error err,s)) :
    (Translate_Linear_To_Physical.interpreted l access).run s = (.error err,s) := by
  have hsplit := isLinearAccessSplitAcross4KBPages_run_of_crosses s l.linear_address l.num_bytes
    (Walk.supported hc) hn cross
  split_setup
  change (do
    let ta ← Translate (firstPageAccess l) access
    let tb ← Translate (secondPageAccess l) access
    pure (splitTranslation l ta tb) : Walk.Action Address_Translation).run s = _
  exact specM_bind_run_error _ _ h

theorem secondError (hc : s.CR0 = 0x80010033#64) (hn : 0 < l.num_bytes)
    (cross : 4096 < (l.linear_address.toNat : Int) % 4096 + l.num_bytes)
    {ta : Translation} (ha : (Translate (firstPageAccess l) access).run s = (.ok ta,s))
    (h : (Translate (secondPageAccess l) access).run s = (.error err,s)) :
    (Translate_Linear_To_Physical.interpreted l access).run s = (.error err,s) := by
  have hsplit := isLinearAccessSplitAcross4KBPages_run_of_crosses s l.linear_address l.num_bytes
    (Walk.supported hc) hn cross
  split_setup
  spec_bind_with ha
  exact specM_bind_run_error _ _ h

end Kernel.Proofs.Direct.UserAccess
