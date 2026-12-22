import Kernel.Proofs.UserCopyVisits

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open NetRun.DenialVisit
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def Handles (test : RowTest) : Prop :=
  ∀ {w e sig b k i n ip}, PhysicalEntry LiveQueueVisits w e sig b k i →
    IssuedCall w e sig b k i n ip →
    test (regRax (traceWith e sig b k).cpu).toNat i (traceWith e sig b) k →
    VisitPlan w e sig b k (k+1)

structure FreshRows : Prop where
  read : Handles (fun r _ _ _ => r = 0)
  write : Handles (fun r _ _ _ => r = 1)
  readv : Handles (fun r _ _ _ => r = 2)
  writev : Handles (fun r _ _ _ => r = 3)
  files : Handles (fun r _ _ _ => r = 4 ∨ 7 ≤ r ∧ r ≤ 11)
  close : Handles (fun r _ _ _ => r = 5)
  seek : Handles (fun r _ _ _ => r = 6)
  paths : Handles (fun r _ _ _ => 12 ≤ r ∧ r ≤ 15)
  chdir : Handles (fun r _ _ _ => r = 16)
  getcwd : Handles (fun r _ _ _ => r = 17)
  memory : Handles (fun r _ _ _ => 18 ≤ r ∧ r ≤ 20)
  arch : Handles (fun r _ _ _ => r = 21)
  fork : Handles (fun r _ _ _ => r = 22)
  denied : Handles (fun r i s k => r = 23 ∧ ExecClosed i s k)
  exec : Handles (fun r i s k => r = 23 ∧ ¬ ExecClosed i s k)
  wait : Handles (fun r _ _ _ => r = 24)
  exit : Handles (fun r _ _ _ => r = 25)
  kill : Handles (fun r _ _ _ => r = 26)
  descriptors : Handles (fun r _ _ _ => 27 ≤ r ∧ r ≤ 29)
  poll : Handles (fun r _ _ _ => r = 30)
  getpid : Handles (fun r _ _ _ => r = 31)
  clock : Handles (fun r _ _ _ => r = 32)
  random : Handles (fun r _ _ _ => r = 33)
  tx : Handles (fun r _ s k => r = 34 ∧ Transport.service KernelLinkMap.pinned s k)
  rx : Handles (fun r _ s k => r = 35 ∧ Transport.service KernelLinkMap.pinned s k)
  token : Handles (fun r _ s k => r = 36 ∧ Transport.service KernelLinkMap.pinned s k)
  refused : Handles (fun r _ s k => Refused r s k)

theorem FreshRows.call (rows : FreshRows) {w e sig b k i n ip}
    (ent : PhysicalEntry LiveQueueVisits w e sig b k i) (req : IssuedCall w e sig b k i n ip) :
    VisitPlan w e sig b k (k+1) := by
  rcases syscallRanges (regRax (traceWith e sig b k).cpu).toNat with
    r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r
  · rcases Nat.eq_zero_or_pos (regRax (traceWith e sig b k).cpu).toNat with zero | pos
    · exact rows.read ent req zero
    exact rows.write ent req (by omega)
  · rcases r with rd | wr | poll
    · exact rows.readv ent req rd
    · exact rows.writev ent req wr
    exact rows.poll ent req poll
  · exact rows.files ent req r
  · exact r.elim (rows.close ent req) (rows.seek ent req)
  · exact rows.paths ent req r
  · exact r.elim (rows.chdir ent req) (rows.getcwd ent req)
  · exact rows.memory ent req r
  · exact rows.arch ent req r
  · exact rows.fork ent req r
  · by_cases closed : ExecClosed i (traceWith e sig b) k
    · exact rows.denied ent req ⟨r,closed⟩
    exact rows.exec ent req ⟨r,closed⟩
  · have which : (regRax (traceWith e sig b k).cpu).toNat = 24 ∨
        (regRax (traceWith e sig b k).cpu).toNat = 25 ∨
        (regRax (traceWith e sig b k).cpu).toNat = 26 := by omega
    rcases which with wait | leave | kill
    · exact rows.wait ent req wait
    · exact rows.exit ent req leave
    exact rows.kill ent req kill
  · exact rows.descriptors ent req r
  · exact rows.getpid ent req r
  · exact r.elim (rows.clock ent req) (rows.random ent req)
  · by_cases service : Transport.service KernelLinkMap.pinned (traceWith e sig b) k
    · rcases r with (tx | rx) | token
      · exact rows.tx ent req ⟨tx,service⟩
      · exact rows.rx ent req ⟨rx,service⟩
      exact rows.token ent req ⟨token,service⟩
    exact rows.refused ent req (.inr ⟨r,service⟩)
  · exact rows.refused ent req (.inl r)

end Kernel.Proofs.Direct.CopyGuard
