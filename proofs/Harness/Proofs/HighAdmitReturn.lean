import Harness.Proofs.HighAdmitProtectedSpec
import Harness.Proofs.HighAdmitProtectedLeaves
import Harness.Proofs.HighAdmitSites23
import Harness.Proofs.HighAdmitSites24
import Harness.Proofs.HighAdmitSites25
import Harness.Proofs.HighAdmitSites26
import Harness.Proofs.HighAdmitSites27
import Harness.Proofs.HighAdmitSites28
import Harness.Proofs.ProcessHighDeliverProtectedSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ServiceElf.Transport (ProtectedWalk SafeReturn)
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

class Helpers : Prop where
  text : ProtectedText
  quote : ProtectedQuoted

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}

variable [StackModel σ]

theorem finish (h : ProtectedWork .send code s t 0x287c) (ptr : gpr t 13 = Routine.send.pointer v.2)
    (len : gpr t 2 = word v.2.length) (rep : Rep t.external v.1)
    (out : Resident t.external providerPtr v.2) (sz : v.2.length ≤ 0x400000) :
    ProtectedReturns .send s v := by
  obtain ⟨a,pa,ga⟩ := at287c (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := at287f pa
  have sp : gpr b 4 = slotSP s 6 := by
    rw [gb,ga]
    change stackPtr t + 0x48 = _
    rw [h.sp,localSP,BitVec.sub_add_cancel]
  obtain ⟨u,back,mem,cert⟩ := restore (h.exit pb sp (x := Routine.send.pointer v.2)
    (y := word v.2.length) (by rw [gb,ga]; exact ptr) (by rw [gb,ga]; exact len)) h.away
  exact h.result back mem rep out sz cert

theorem rejectBoth (h : ProtectedGuarded .send code s t 0x287c)
    (ptr : gpr t 13 = 0) (len : gpr t 2 = 0) : ProtectedReturns .send s (close state) :=
  finish h.toProtectedWork ptr len (stopped h.stop) (by intro _ hi; cases hi) (Nat.zero_le _)

theorem rejectPtr (h : ProtectedGuarded .send code s t 0x287a)
    (ptr : gpr t 13 = 0) : ProtectedReturns .send s (close state) := by
  obtain ⟨u,p,g⟩ := at287a (PrivateCursor.start h.toSite)
  exact rejectBoth (h.move p (by rw [g]; rfl) (by rw [g]; rfl)) (by rw [g]; exact ptr)
    (by rw [g,BitVec.xor_self]; rfl)

theorem reject (h : ProtectedGuarded .send code s t 0x2877) : ProtectedReturns .send s (close state) := by
  obtain ⟨u,p,g⟩ := at2877 (PrivateCursor.start h.toSite)
  exact rejectPtr (h.move p (by rw [g]; rfl) (by rw [g]; rfl))
    (by rw [g,BitVec.xor_self]; rfl)

end

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
