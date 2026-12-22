import Harness.Proofs.HighLinesProtectedSpec
import Harness.Proofs.HighMainCertPath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport (Socket)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u : X86.State σ} {i lo hi : Nat}

theorem fixedStep (edge : CertStep s t) (ip : t.RIP = pcAt i)
    (mem : t.external = s.external) (off : ProtectedOffset i := by decide) :
    ProtectedWalk s t :=
  .one edge ⟨fun _ _ => by rw [mem],.still mem⟩ (by
    unfold ProtectedTarget
    rw [ip]
    exact ⟨off.1,off.2.1,fun eq => (off.2.2 eq).elim⟩)

structure CheckedPath (s t : X86.State σ) (room : Prop) : Prop where
  cert : CertWalk s t
  guarded : room → ProtectedWalk s t

theorem CheckedPath.fixed {room : Prop} (h : ProtectedWalk s t) : CheckedPath s t room :=
  ⟨h.walk,fun _ => h⟩

structure ReturnPath (s t : X86.State σ) : Prop where
  cert : CertWalk s t
  guarded : SafePC t.RIP → ProtectedWalk s t

theorem returnStep (edge : CertStep s t) (mem : t.external = s.external) :
    ReturnPath s t :=
  ⟨.one edge,fun safe => .one edge ⟨fun _ _ => by rw [mem],.still mem⟩
    ⟨safe.1,safe.2.1,fun eq => (safe.2.2 eq).elim⟩⟩

theorem ReturnPath.before (last : ReturnPath t u) (walk : ProtectedWalk s t) :
    ReturnPath s u :=
  ⟨walk.walk.join last.cert,fun safe => walk.join (last.guarded safe)⟩

variable [DataModel σ]

theorem bufferStep (edge : CertStep s t) (ip : t.RIP = pcAt i) (ch : Binary.Change s t lo hi)
    (end_ : hi ≤ Launch.Machine.dstAddr.toNat := by decide)
    (start : 0x100160390 ≤ lo := by decide)
    (off : ProtectedOffset i := by decide) : ProtectedWalk s t :=
  .one edge ⟨Code.preserve ch (.inl end_) (.inl (Nat.le_trans end_ (by decide))),
    .above ch start⟩ (by
    unfold ProtectedTarget
    rw [ip]
    exact ⟨off.1,off.2.1,fun eq => (off.2.2 eq).elim⟩)

theorem stackStep (edge : CertStep s t) (ip : t.RIP = pcAt i) (ch : Binary.Change s t lo hi)
    (start : Launch.Machine.srcEnd ≤ lo)
    (off : ProtectedOffset i := by decide) : ProtectedWalk s t :=
  .one edge ⟨Code.preserve ch (.inr (Nat.le_trans (by decide) start)) (.inr start),
    .stack ch start⟩ (by
    unfold ProtectedTarget
    rw [ip]
    exact ⟨off.1,off.2.1,fun eq => (off.2.2 eq).elim⟩)

end

variable {strict : Bool} {A : Journal} {n : Nat} {z : Socket} {s u : Slot.CPU}

theorem roomEq {d : Nat} (room : Room strict s d) (sp : stackPtr u = stackPtr s) :
    Room strict u d := by
  unfold Room at *
  rw [sp]
  exact room

theorem roomDown {d e : Nat} (room : Room strict s d) (dist : (stackPtr u).toNat + (d-e) =
    (stackPtr s).toNat) (le : e ≤ d := by decide) : Room strict u e := by
  cases strict with
  | false => exact True.intro
  | true =>
    change Secure.globalEnd + d ≤ (stackPtr s).toNat ∧ (stackPtr s).toNat ≤ 0x103ff0000 at room
    change Secure.globalEnd + e ≤ (stackPtr u).toNat ∧ (stackPtr u).toNat ≤ 0x103ff0000
    omega

def Observation (A : Journal) : Prop := Ordinary A ∨ ProtectedOrdinary A

theorem Observation.back (o : Observation A) (v : A.visit n z s)
    (walk : ReturnPath s u) (dest : A.dest u.RIP) (same : SameTransport s u) :
    A.cut n ∨ ∃ m, n ≤ m ∧ A.visit m z u ∧ A.span n m [] ∧ (n = m → s = u) := by
  rcases o with normal | key
  · exact normal.run v (CleanProtectedWalk.forgetWalk walk.cert) dest same
  rcases key.walk v (walk.guarded (key.target _ dest)) same dest with cut | ⟨m,le,eq,next,span⟩
  · exact .inl cut
  exact .inr ⟨m,le,next,span,eq⟩

theorem Observation.run (o : Observation A) (v : A.visit n z s)
    (walk : ProtectedWalk s u) (dest : A.dest u.RIP) (same : SameTransport s u) :
    A.cut n ∨ ∃ m, n ≤ m ∧ A.visit m z u ∧ A.span n m [] ∧ (n = m → s = u) :=
  o.back v ⟨walk.walk,fun _ => walk⟩ dest same

theorem Observation.move (o : Observation A) (v : A.visit n z s)
    (walk : ProtectedWalk s u) (dest : A.dest u.RIP) (same : SameTransport s u)
    (neq : s.RIP ≠ u.RIP) :
    A.cut n ∨ ∃ m, n < m ∧ A.visit m z u ∧ A.span n m [] := by
  rcases o.run v walk dest same with cut | ⟨m,le,next,span,stuck⟩
  · exact .inl cut
  exact .inr ⟨m,Nat.lt_of_le_of_ne le (fun eq => neq (congrArg (·.RIP) (stuck eq))),next,span⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
