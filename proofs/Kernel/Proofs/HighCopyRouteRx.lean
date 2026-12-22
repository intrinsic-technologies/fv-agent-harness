import Kernel.Proofs.HighCopyRouteShadow

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.Route.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Direct.HighCopy (packet_at)
open Direct.RunService (source Reading)
open Direct.HighCert (OffKey Protects mask_buffers mask_bulk_log)
open Kernel.Proofs.Direct.UserCopy.Bulk (Buffers Success user journal)
open Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
  (mask_request RxEntry RxWindow RxJournal RxResult RxOutcome rxCount rxFit)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {va len cap : Addr} {i : Fin 16} {m : Ram} {wr : Bool}

theorem guarded_success (hw : valid w) (ne : len ≠ 0)
    (good : Direct.UserCopy.Access.result m wr i va len = 0) :
    ∃ n, ∀ {D J k q s ret x}, StackOnly.UserCopy.Bulk.Request m wr i va len s ret x →
      user (!wr) x = k → Buffers SlotModel.HighCert.Writable D wr i k q len s x.ram →
      OffKey w q len.toNat → Protects w J →
      (∀ a v, journal wr x.ram i va q len.toNat a v → J a v) →
      Checked w D J True n x (Success wr i va q len s ret x) := by
  obtain ⟨n,run⟩ := UserCopy.Bulk.success ne good
  refine ⟨n,?_⟩
  intro D J k q s ret x req arg buf off safe record
  have proof := run (J := J) (mask_request hw req) arg (mask_buffers hw buf off)
    (fun a v log => record a v (mask_bulk_log hw buf.tree off log))
  apply ((proof.ofShadow hw safe).fixed hw safe).weaken
  rintro y ⟨⟨z,post,out⟩,keep⟩
  exact out.bulk_success keep hw buf.tree off post

variable {pkt : RxCompletion} {x y : View} {n : Nat}
variable {e : PlatformEnv} {sig : SignalSchedule} {base b : PlatformState}
variable {h k : Nat} {live : List RxCompletion}

theorem rxCopy (hw : valid w) (active : Reading e sig base h pkt live k b)
    (tree : UserState.Tree b.cpu.external 0) (back : UserRun.SlotBacked b.cpu.external 0)
    (va cap : Addr) :
    ∃ n, ∀ {y}, RxEntry pkt va cap (view b) y →
      Checked w (RxWindow pkt cap) (RxJournal pkt va cap b.cpu.external) True n y
        (RxResult pkt va cap y) := by
  by_cases ne : rxCount pkt cap = 0
  · refine ⟨32,?_⟩
    intro y entry
    have req := StackOnly.UserCopy.Bulk.Request.ofSlot entry.request
    exact .ofStart ((UserCopy.Bulk.empty ne req).weaken fun _ p =>
      p.noCopy (by rw [Direct.UserCopy.Access.result,ite_eq_left ne]) (.inl ne))
  by_cases good : Direct.UserCopy.Access.result b.cpu.external true 0 va (rxCount pkt cap) = 0
  · obtain ⟨n,run⟩ := guarded_success hw ne good
    have packet := packet_at active
    have hi : (source pkt).toNat + pkt.len ≤ 0x1620000 := packet.range.2.2
    have fit := rxFit pkt cap
    refine ⟨n,?_⟩
    intro y entry
    have req := StackOnly.UserCopy.Bulk.Request.ofSlot entry.request
    have eq := (Direct.UserCopy.Access.result_frame req.frame true va (rxCount pkt cap)).trans good
    refine (run req rfl (entry.buffers active tree back) (.low hw (by omega)) (.rx hw)
      (fun _ _ log => entry.log tree packet log)).weaken ?_
    exact fun _ p => p.complete eq ne
  obtain ⟨n,run⟩ := UserCopy.Bulk.rejected good
  refine ⟨n,?_⟩
  intro y entry
  have req := StackOnly.UserCopy.Bulk.Request.ofSlot entry.request
  have eq := (Direct.UserCopy.Access.result_frame req.frame true va (rxCount pkt cap)).trans
    ((Direct.UserCopy.Access.result_cases b.cpu.external true 0 va (rxCount pkt cap)).resolve_left good)
  exact .ofStart ((run req).weaken fun _ p => p.noCopy eq (.inr (by decide)))

theorem rxBranch (copy : Checked w (RxWindow pkt cap) (RxJournal pkt va cap x.ram) True n y
    (RxResult pkt va cap y)) :
    Checked w (RxWindow pkt cap) (RxJournal pkt va cap x.ram) True (n+4) y
      (RxOutcome pkt va cap y) := by
  refine copy.bind ?_
  intro z post
  exact .ofDirect ((HighCopy.Rx.repost post.pc).weaken fun _ branch => ⟨z,post,branch⟩)

end Kernel.Proofs.Direct.SlotModel.StackOnly.Route.HighCert
