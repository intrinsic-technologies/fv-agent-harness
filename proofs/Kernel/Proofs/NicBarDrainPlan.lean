import Kernel.Proofs.NicBarDrainScan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.Drain
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Proofs.Registry
open EntryRestore.Nic.Link (counter)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Entry (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (start : Nat) (p : Addr) (op : UInt8)
    (n h : Nat) (up : Bool) (i : Nat) (x : PlatformState) : Prop where
  ready : Ready w e x
  head : Header.Start p op h up x
  count : x.cpu.GPR[1] = bump n
  saved : Saved e sig b start h up i x

structure Finished (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (start : Nat) (stop : Addr) (op : UInt8) (n h : Nat)
    (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState)
    : Prop extends Scan w e sig op i x j y where
  pc : y.cpu.RIP = stop
  status : y.cpu.GPR[2] = 1 ∨ y.cpu.GPR[2] = 2
  head : ∃ q level, h ≤ q ∧ q ≤ h+n ∧ y.cpu.GPR[counter op].toNat = q ∧
    Saved e sig b start q level j y ∧ (h = q → word y = word x)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y : PlatformState} {start i j k h n : Nat} {op : UInt8} {up : Bool}
  {p pc more stop : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem Saved.sameWord (a : Saved e sig b start h up i x)
    (c : Saved e sig b start h up j y) : word y = word x := by
  have eq := a.phase.symm.trans c.phase
  rcases a.bit with old|old <;> rcases c.bit with new|new <;> simp [old,new] at eq ⊢

theorem Finished.prepend (first : Scan w e sig op i x k a)
    (rest : Finished w e sig b start stop op n (h+1) k a j y) :
    Finished w e sig b start stop op (n+1) h i x j y := by
  obtain ⟨q,level,lo,hi,count,saved,_⟩ := rest.head
  exact ⟨first.trans rest.toScan,rest.pc,rest.status,q,level,by omega,by omega,count,saved,by omega⟩

private theorem continueScan (code : Header.Sites p op)
    (pre : Entry w e sig b start p op (n+1) h up i x)
    (initial : Scan w e sig op i x k a)
    (head : a.cpu.GPR[counter op].toNat = h+1)
    {level : Bool} (saved : Saved e sig b start (h+1) level k a)
    (tail : Counted w e sig p stop n k a j y) :
    Finished w e sig b start stop op (n+1) h i x j y ∨
      (0 < n ∧ Scan w e sig op i x j y ∧ Entry w e sig b start p op n (h+1) level j y) := by
  have path := initial.trans (Scan.count tail saved.state)
  have now := saved.quiet tail.toGroupSpan
  have after : y.cpu.GPR[counter op].toNat = h+1 := by rw [tail.head code,head]
  by_cases last : n = 0
  · exact .inl ⟨path,tail.next.trans (ite_eq_left last),.inr (tail.full last),
      h+1,level,by omega,by omega,after,now,by omega⟩
  obtain ⟨bp,base⟩ := path.base code
  exact .inr ⟨by omega,path,path.ready,⟨tail.next.trans (ite_eq_right last),
    bp.trans pre.head.bp,after,base.trans pre.head.base,now.state⟩,tail.count,now⟩

theorem plan (code : Header.Route p pc more stop op) (budget : Counter p more stop)
    (he : EnvValid c6iMetalLayout e) (n : Nat) (positive : 0 < n)
    (small : n ≤ 16) (fits : h+n < 2^32)
    (pre : Entry w e sig b start p op n h up i x) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (Finished w e sig b start stop op n h i x) := by
  induction n generalizing i x h up with
  | zero => omega
  | succ n ih =>
    apply (code.plan (i := i) (sig := sig) he pre.ready pre.head).bind
    intro k a body
    obtain ⟨regs,route⟩ := action code.toSites (by omega) pre.saved body
    have initial := Scan.iteration body regs
    rcases route with ⟨exit,status,head,saved⟩|⟨ip,head,level,saved⟩
    · exact .here ⟨initial,exit,status,h,up,Nat.le_refl _,by omega,head,saved,
        fun _ => pre.saved.sameWord saved⟩
    have off : 1 ∉ changed op := by rcases code.which with rfl|rfl <;> decide
    have count := (regs 1 (by decide) off).trans pre.count
    apply (budget.plan (i := k) (sig := sig) he body.ready ip count (by omega)).bind
    intro l z tail
    rcases continueScan code.toSites pre initial head saved tail with done|⟨pos,path,next⟩
    · exact .here done
    exact (ih pos (by omega) (by omega) next).weaken fun rest =>
      Finished.prepend path rest

end Kernel.Proofs.Direct.NicBar.Drain
