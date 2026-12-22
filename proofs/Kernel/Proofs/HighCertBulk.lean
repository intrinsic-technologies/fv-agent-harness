import Kernel.Proofs.HighCertMasked
import Kernel.Proofs.UserCopyRunSlotSuccess
import Kernel.Proofs.UserCopyRunComplete

namespace Kernel.Proofs.Direct.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable UserCopy UserCopy.Bulk
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {x y z : View} {n : Nat} {q k s ret va len p : Addr} {v : UInt8}
variable {P D : Addr → Prop} {i : Fin 16} {m : Ram} {wr : Bool}

theorem mask_buffers (hw : valid w) (buf : Buffers P D wr i k q len s x.ram)
    (off : OffKey w q len.toNat) : Buffers P D wr i k q len s (mask w x).ram :=
  ⟨buf.tree.frame ((mask_tables hw x i).mono fun _ h => h.bounds),mask_backed hw buf.backed,
    buf.kernel.offKey off (mask_frame w x),buf.stable,buf.spill,buf.apart,buf.fixed⟩

theorem mask_bulk_log (hw : valid w) (tree : UserState.Tree x.ram i) (off : OffKey w q n)
    (log : journal wr (mask w x).ram i va q n p v) : journal wr x.ram i va q n p v := by
  cases wr
  · exact mask_tx hw tree log
  · exact mask_rx hw tree off log

theorem Shadow.bulk_success (out : Shadow w z y) (keep : Frame (Fixed w) x.ram y.ram)
    (hw : valid w) (tree : UserState.Tree x.ram i) (off : OffKey w q len.toNat)
    (post : Success wr i va q len s ret (mask w x) z) : Success wr i va q len s ret x y := by
  have openSlot : ∀ a, (c6iMetalLayout.slotRange i).contains a → ¬ w.inPayload 3 a :=
    fun _ hit key => (UserRun.fixed_away (i := i) hw (.inr (.inl key))).1 hit
  refine ⟨out.bulk_post keep post.toPost,?_,?_,?_⟩
  · intro j hj
    obtain ⟨a,map,read⟩ := post.bytes j hj
    have slot := openSlot a (userByteAddress_in_slot map)
    refine ⟨a,(mask_address hw tree).mp map,?_⟩
    have target : ¬ w.inPayload 3 (vaOf wr a (q+bump j)) := by
      cases wr
      · exact off j hj
      · exact slot
    have source : ¬ w.inPayload 3 (vaOf wr (q+bump j) a) := by
      cases wr
      · exact slot
      · exact off j hj
    exact (out.mem _ target).trans (read.trans (mask_frame w x _ source))
  · intro a ha
    rw [out.mem a (openSlot a ha)]
    exact post.backed a ha
  · intro a ha present
    by_cases key : w.inPayload 3 a
    · rw [keep a (.inr (.inl key))]
      exact present
    · rw [out.mem a key]
      apply post.keep a ha
      rw [mask_frame w x a key]
      exact present

theorem guarded_success (hw : valid w) (ne : len ≠ 0) (good : Access.result m wr i va len = 0) :
    ∃ n, ∀ {D J k q s ret x}, Request m wr i va len s ret x → user (!wr) x = k →
      Buffers Writable D wr i k q len s x.ram → OffKey w q len.toNat → Protects w J →
      (∀ a v, journal wr x.ram i va q len.toNat a v → J a v) →
      Guarded w D J n x (Success wr i va q len s ret x) := by
  obtain ⟨n,run⟩ := success ne good
  refine ⟨n,?_⟩
  intro D J k q s ret x req arg buf off safe record
  have proof := run (J := J) (mask_request hw req) arg (mask_buffers hw buf off)
    (fun a v log => record a v (mask_bulk_log hw buf.tree off log))
  apply ((proof.ofShadow hw safe).fixed hw safe).weaken
  rintro y ⟨⟨z,post,out⟩,keep⟩
  exact out.bulk_success keep hw buf.tree off post

theorem guarded_copy (hw : valid w) (m : Ram) (wr : Bool) (i : Fin 16) (va len : Addr) :
    ∃ n, ∀ {D J q s ret x}, Request m wr i va len s ret x →
      (len ≠ 0 → Access.result m wr i va len = 0 →
        Buffers Writable D wr i (user (!wr) x) q len s x.ram) →
      (len ≠ 0 → Access.result m wr i va len = 0 → OffKey w q len.toNat) →
      (len ≠ 0 → Access.result m wr i va len = 0 → Protects w J) →
      (len ≠ 0 → Access.result m wr i va len = 0 →
        ∀ a v, journal wr x.ram i va q len.toNat a v → J a v) →
      Guarded w D J n x (UserCopy.Bulk.Result wr i va q len s ret x) := by
  by_cases ne : len = 0
  · refine ⟨32,?_⟩
    intro D J q s ret x h _ _ _ _
    exact Guarded.ofDirect ((empty ne h).weaken fun _ p =>
      p.noCopy (by rw [Access.result,ite_eq_left ne]) (.inl ne))
  by_cases good : Access.result m wr i va len = 0
  · obtain ⟨n,run⟩ := guarded_success hw ne good
    refine ⟨n,?_⟩
    intro D J q s ret x h b off safe log
    have eq := (Access.result_frame h.frame wr va len).trans good
    exact (run h rfl (b ne good) (off ne good) (safe ne good) (log ne good)).weaken
      fun _ p => p.complete eq ne
  obtain ⟨n,run⟩ := rejected good
  refine ⟨n,?_⟩
  intro D J q s ret x h _ _ _ _
  have eq := (Access.result_frame h.frame wr va len).trans
    ((Access.result_cases m wr i va len).resolve_left good)
  exact Guarded.ofDirect ((run h).weaken fun _ p => p.noCopy eq (.inr (by decide)))

end Kernel.Proofs.Direct.HighCert

namespace Kernel.Proofs.Direct.SlotModel.HighCert
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
slot_rule HighCert.guarded_success
slot_rule HighCert.guarded_copy
end Kernel.Proofs.Direct.SlotModel.HighCert
