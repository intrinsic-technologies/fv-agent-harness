import Harness.Proofs.ServiceLaunchPage
import Harness.Spec.Agent.Page

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.PacketFilter
open Kernel.Spec.Guarantees Kernel.Spec.PageTable

namespace Page

theorem consume_start (m : MacAddr) (online : Bool) (file : ByteArray) :
    consume (startPage m online) file = (delivered m online file, zeros 4096) := by
  rw [consume,fromKernel,delivered,parse]
  cases online <;>
    simp [networkOnly,macAt (d := absent) (by decide),
      show MacAddr.isValidUnicast zeroMac = false by decide]

theorem delivered_exact {mac : MacAddr} {on : Bool}
    {x : Launch} {file : ByteArray} (ok : delivered mac on file = some x) :
    on = true ∧ MacAddr.isValidUnicast mac = true ∧ validToken file = true ∧
      x = fields file mac := by
  unfold delivered at ok
  split at ok <;> try contradiction
  rename_i h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1,h.1.2,h.2,(Option.some.inj ok).symm⟩

variable {r : Machine} {k : Nat} {out : NicResult}

theorem atEntry (h : First cuts r k out) : Entered r k out := by
  have hr : roles r k out := h.2.2
  obtain ⟨user,cr,_,_,_,status,_,_,page,scrub⟩ := hr
  exact ⟨atFirst h, worldPolicy r, user, cr, status, (congrArg (fun p => consume p (r.world.payload 3)) page).trans (consume_start _ _ _),scrub⟩

theorem Entered.noLaunch (e : Entered r k out) (off : offline r out) :
    (launch r k).1 = none := by
  rw [e.handoff]
  simp only
  cases ok : delivered r.world.deviceMac (decide (out = .online)) (r.world.payload 3) with
  | none => rfl
  | some x =>
    obtain ⟨on,mac,valid,_⟩ := delivered_exact ok
    rcases off with no | no | no
    · exact (no (of_decide_eq_true on)).elim
    · simp [mac] at no
    · simp [valid] at no

end Page
end JobChannel.HTTPS.Agent
