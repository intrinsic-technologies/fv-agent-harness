import Kernel.Proofs.UserRunRequestAt
import Kernel.Proofs.UserRunUntil

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n : Nat} {b c : PlatformState} {ip sp : Addr} {up : Bool}

theorem AtUser.firstRequestPrefix (src : AtUser w sig k 0 c) (hb : Booted pin w e b)
    (path : Span e sig (RunEdge w e sig) 0 b k c)
    (tables : TableFrame b c)
    (first : Registry.FirstState (traceWith e sig b) k)
    (out : Registry.Returned w e sig b up ip sp (SysTransition.sanitize 2) k c)
    (dev : if up then RunService.Managed e sig b 0 k c else RunService.Unused e sig b k c)
    (lo : k ≤ n)
    (b0 : userMappedByte c.cpu.external c.cpu.RIP.toNat 0xb8 0)
    (b1 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 1#64).toNat 31 0)
    (b2 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 2#64).toNat 0 0)
    (b3 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 3#64).toNat 0 0)
    (b4 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 4#64).toNat 0 0)
    (b5 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 5#64).toNat 0x0f 0)
    (b6 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 6#64).toNat 5 0) :
    let s := traceWith e sig b
    (Span e sig (UserEdge w e sig b 0) k c (n+1) (s (n+1)) ∧
      ((∃ l, n < l ∧ l ≤ n+2 ∧ RunNmi.UserPauses 0 w e sig k c l (s l)) ∨
        ∃ m, m ≤ n ∧ RunNmi.UserPauses 0 w e sig k c m (s m) ∧
          Transition w e sig b m (s m) 0 (s (m+1)) (obsWith e sig b m) ∧
          AtUser w sig (m+1) 0 (s (m+1)) ∧ regRax (s (m+1)).cpu = 31 ∧
          ∃ l, n < l ∧ l ≤ n+2 ∧ RunNmi.UserPauses 0 w e sig (m+1) (s (m+1)) l (s l))) ∨
    ∃ m j, j ≤ n ∧ RunNmi.UserPauses 0 w e sig k c m (s m) ∧
      Transition w e sig b m (s m) 0 (s (m+1)) (obsWith e sig b m) ∧
      AtUser w sig (m+1) 0 (s (m+1)) ∧ regRax (s (m+1)).cpu = 31 ∧
      RunNmi.UserPauses 0 w e sig (m+1) (s (m+1)) j (s j) ∧
      Span e sig (UserEdge w e sig b 0) k c (j+1) (s (j+1)) ∧
      IssuedCall w e sig b j 0 3 (BitVec.add c.cpu.RIP 7#64) ∧
      Transition w e sig b j (s j) 0 (s (j+1)) (obsWith e sig b j) ∧
      regRax (s j).cpu = 31 ∧ TableFrame b (s (j+1)) ∧
      (if up then RunService.Managed e sig b 0 (j+1) (s (j+1))
        else RunService.Unused e sig b (j+1) (s (j+1))) ∧
      Span e sig (UserEdge w e sig b 0) k c j (s j) ∧
      Span e sig (RunEdge w e sig) 0 b (j+1) (s (j+1)) := by
  obtain ⟨own,rs,bal⟩ := src.firstOwner first out.state
  rcases src.requestUntil hb path up dev own rs bal lo with
    ⟨hist,pair⟩ | ⟨m,ma,before,ready⟩
  · exact .inl ⟨hist,.inl pair⟩
  obtain ⟨history,load,cpu,_,number,_,owner,roles,files,_,device,p,_⟩ :=
    src.pidAt hb path tables first out dev before ready b0 b1 b2 b3 b4
  rcases Nat.eq_or_lt_of_le ma with last | more
  · subst n
    exact .inl ⟨history,.inr ⟨m,Nat.le_refl _,before,load,cpu,number,
      m+1,Nat.lt_succ_self _,Nat.le_succ _,.nil _ _⟩⟩
  rcases cpu.requestUntil hb p up device owner roles files (Nat.succ_le_of_lt more) with
    ⟨hist,pair⟩ | ⟨j,le,pauses,req⟩
  · exact .inl ⟨history.trans hist,.inr ⟨m,ma,before,load,cpu,number,pair⟩⟩
  obtain ⟨_,_,_,rest⟩ := src.firstRequestAt hb path tables first out dev before ready
    pauses req b0 b1 b2 b3 b4 b5 b6
  exact .inr ⟨m,j,le,before,load,cpu,number,pauses,rest⟩

end Kernel.Proofs.Direct.UserRun
