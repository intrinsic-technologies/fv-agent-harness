import Harness.Proofs.HighMainSpec
import Harness.Proofs.ProcessTransportPollClockCert

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open Slot.ProcessLaunch (ServiceGuest)
open JobChannel.Startup (pcAt)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

/-- Only an actual return to the original service at a covered cut supplies
the file for the continuation after its startup read. -/
def TokenReturn : Prop :=
  ∀ {r : KernelRun} {k t j l : Nat} {a issue : Slot.CPU},
    Horizon r k t → ViewAt r k t → k ≤ j → l ≤ t →
    Boundary r j issue → Entered r j t issue → Resumed r j l →
    Launch.Machine.Pending a issue (pcAt 0x49b8) (Slot.pageOf r k) →
    ∃ back, Boundary r l back ∧ Launch.Machine.ReadResult issue back (r.world.payload 3)

/-- A plan for service startup. The successful page check stops at the token
read. Its continuation is valid for every actual return satisfying the file
semantics. In particular, it supplies no synthetic syscall return. -/
def TokenPlan (r : KernelRun) (k : Nat) (start : Slot.CPU)
    (segment : Slot.CPU → Slot.CPU → Prop) (post : Slot.CPU → Prop) : Prop :=
  (Page.network (Slot.pageOf r k) = false ∧ ∃ t, segment start t ∧ post t) ∨
  (Page.network (Slot.pageOf r k) = true ∧ ∃ a issue, segment start issue ∧
    Launch.Machine.Pending a issue (pcAt 0x49b8) (Slot.pageOf r k) ∧
    ∀ back, Launch.Machine.ReadResult issue back (r.world.payload 3) →
      ∃ t, segment back t ∧ post t)

theorem TokenPlan.bind {r : KernelRun} {k : Nat} {start : Slot.CPU}
    {segment next : Slot.CPU → Slot.CPU → Prop} {post result : Slot.CPU → Prop}
    (plan : TokenPlan r k start segment post)
    (first : ∀ a, segment start a → next start a)
    (last : ∀ s t, segment s t → post t → ∃ u, next s u ∧ result u) :
    TokenPlan r k start next result := by
  rcases plan with ⟨no,t,walk,done⟩ | ⟨yes,a,issue,walk,call,resume⟩
  · exact .inl ⟨no,last _ _ walk done⟩
  · refine .inr ⟨yes,a,issue,first _ walk,call,?_⟩
    intro back read
    obtain ⟨t,tail,done⟩ := resume back read
    exact last _ _ tail done

def ClockStart (r : KernelRun) (k : Nat) (root x : Slot.CPU) : Prop :=
  ∃ y a : Slot.CPU, CertClockCall x y a 0x49c0 ∧
    ∀ {env : Secure.Environment Slot.Mem} {b : Slot.CPU} {v : Clock.Reading},
      env.syscall a b → Clock.Response a b v →
      ∃ u, CertWalk b u ∧ Code.Header root u (Main.bootKey r k) (Main.start v.ns.toNat) ∧
        Code.Prefix .requestHead u [] ∧ AppWalk.Resting r k {} u ∧
        Code.Supplies root ∧ Decode.Loaded root.external

def BootClock : Prop :=
  ∀ {r : KernelRun} {k : Nat} {s root : Slot.CPU},
    ServiceGuest r k s → ColdMain r k s root →
    TokenPlan r k root CertWalk (ClockStart r k root)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
