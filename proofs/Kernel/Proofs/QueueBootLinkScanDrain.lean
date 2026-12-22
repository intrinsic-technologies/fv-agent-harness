import Kernel.Proofs.QueueBootLinkScanLeaf
import Kernel.Proofs.NicBarDrainDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.Drain
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Proofs.Registry
open EntryRestore.Nic.Link (counter)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

abbrev QueueSpanAll (e : PlatformEnv) (sig : SignalSchedule) (i : Nat) (x : PlatformState) (j : Nat)
    (y : PlatformState) : Prop :=
  ∀ {b : PlatformState}, RunService.BootRx e sig b i x →
    Span e sig (RunService.LinkScanCheck e sig) i x j y

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y z : PlatformState} {start i j k l h n : Nat} {op : UInt8} {up : Bool}
  {p pc more stop down next : Addr} {old : Fin 32}

theorem continueScanQ (code : Header.Sites p op)
    (pre : Entry w e sig b start p op (n+1) h up i x)
    (initial : Scan w e sig op i x k a) (iniQ : QueueSpanAll e sig i x k a)
    (head : a.cpu.GPR[counter op].toNat = h+1)
    {level : Bool} (saved : Saved e sig b start (h+1) level k a)
    (tail : Counted w e sig p stop n k a j y) :
    (Finished w e sig b start stop op (n+1) h i x j y ∧ QueueSpanAll e sig i x j y) ∨
      (0 < n ∧ (Scan w e sig op i x j y ∧ QueueSpanAll e sig i x j y) ∧
        Entry w e sig b start p op n (h+1) level j y) := by
  have path := initial.trans (Scan.count tail saved.state)
  have pathQ : QueueSpanAll e sig i x j y :=
    fun rx => (iniQ rx).trans (tail.toGroupSpan.queueSpan (initial.rx rx))
  have now := saved.quiet tail.toGroupSpan
  have after : y.cpu.GPR[counter op].toNat = h+1 := by rw [tail.head code,head]
  by_cases last : n = 0
  · exact .inl ⟨⟨path,tail.next.trans (ite_eq_left last),.inr (tail.full last),
      h+1,level,by omega,by omega,after,now,by omega⟩,pathQ⟩
  obtain ⟨bp,base⟩ := path.base code
  exact .inr ⟨by omega,⟨path,pathQ⟩,path.ready,⟨tail.next.trans (ite_eq_right last),
    bp.trans pre.head.bp,after,base.trans pre.head.base,now.state⟩,tail.count,now⟩

theorem planQ (code : Header.Route p pc more stop op) (budget : Counter p more stop)
    (he : EnvValid c6iMetalLayout e) (n : Nat) (positive : 0 < n)
    (small : n ≤ 16) (fits : h+n < 2^32)
    (pre : Entry w e sig b start p op n h up i x) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (fun j y => Finished w e sig b start stop op n h i x j y ∧ QueueSpanAll e sig i x j y) := by
  induction n generalizing i x h up with
  | zero => omega
  | succ n ih =>
    apply (code.plan (i := i) (sig := sig) he pre.ready pre.head).bind
    intro k a body
    obtain ⟨regs,route⟩ := action code.toSites (by omega) pre.saved body
    have initial := Scan.iteration body regs
    have iniQ : QueueSpanAll e sig i x k a := fun rx => body.queueSpan rx
    rcases route with ⟨exit,status,head,saved⟩|⟨ip,head,level,saved⟩
    · exact .here ⟨⟨initial,exit,status,h,up,Nat.le_refl _,by omega,head,saved,
        fun _ => pre.saved.sameWord saved⟩,iniQ⟩
    have off : 1 ∉ changed op := by rcases code.which with rfl|rfl <;> decide
    have count := (regs 1 (by decide) off).trans pre.count
    apply (budget.plan (i := k) (sig := sig) he body.ready ip count (by omega)).bind
    intro l z tail
    rcases continueScanQ code.toSites pre initial iniQ head saved tail with done|⟨pos,⟨path,pathQ⟩,next⟩
    · exact .here done
    exact (ih pos (by omega) (by omega) next).weaken fun rest =>
      ⟨Finished.prepend path rest.1,fun rx => (pathQ rx).trans (rest.2 (path.rx rx))⟩

theorem Loop.afterScanQ (code : Loop p stop down next op old) (he : EnvValid c6iMetalLayout e)
    (pre : Start w e sig b start p op old h up i x) (bound : h+32 < 0xffffffff)
    (scan : Finished w e sig b start stop op 16 h i x k z) (scanQ : QueueSpanAll e sig i x k z) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) k z
      (fun j y => Round w e sig b start down next op h i x j y ∧ QueueSpanAll e sig i x j y) := by
  obtain ⟨exit,test,dst,sites,check⟩ := code.tail
  obtain ⟨q,level,lo,hi,count,saved,same⟩ := scan.head
  have prev : z.cpu.GPR[old].toNat = h :=
    (congrArg BitVec.toNat (scan.keep _ old.isLt code.keep)).trans pre.oldHead
  have bar := (scan.keep 14 (by decide) (by rcases code.which with rfl|rfl <;> decide)).trans pre.bar
  have room : q+16 < 0xffffffff := by omega
  apply (sites.plan (sig := sig) (i := k) he scan.ready scan.pc prev count scan.status lo room bar).bind
  intro l a sent
  have active : z.nic.dev.resetting = false :=
    (congrArg Ena.Device.resetting scan.same).trans pre.active
  have group : z.nic.dev.ctrl.groups = x.nic.dev.ctrl.groups :=
    congrArg (fun dev => dev.ctrl.groups) scan.same
  have off : z.nic.dev.ctrl.disabled = x.nic.dev.ctrl.disabled :=
    congrArg (fun dev => dev.ctrl.disabled) scan.same
  have out := sent.complete sites saved active (by rw [group,off]; exact pre.groups)
    (scan.credits.trans pre.settled.paid) room
  have free : 5 ∉ [(Ack.srcReg dst).val] := by
    have := sites.dstReg
    simp
    omega
  have bp := (out.keep 5 (by decide) free).trans
    ((scan.keep 5 (by decide) (by rcases code.which with rfl|rfl <;> decide)).trans pre.bp)
  have st : a.cpu.GPR[2] = 1 ∨ a.cpu.GPR[2] = 2 := by rw [out.status]; exact scan.status
  apply (check.plan (i := l) (sig := sig) he out.ready out.pc bp st).weaken
  intro j y jump
  exact ⟨code.finish pre scan.toScan lo hi count saved same sites out jump,fun rx =>
    ((scanQ rx).trans (sent.queueSpan (scan.rx rx))).trans
      (jump.toGroupSpan.queueSpan (sent.rx (scan.rx rx)))⟩

theorem Loop.planQ (code : Loop p stop down next op old) (he : EnvValid c6iMetalLayout e)
    (pre : Start w e sig b start p op old h up i x) (bound : h+32 < 0xffffffff) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (fun j y => Round w e sig b start down next op h i x j y ∧ QueueSpanAll e sig i x j y) := by
  obtain ⟨_,_,body,budget⟩ := code.scan
  apply (Kernel.Proofs.Direct.NicBar.Drain.planQ body budget he 16 (by decide) (by decide) (by omega) pre.entry).bind
  intro k z scan
  exact code.afterScanQ he pre bound scan.1 scan.2

end Kernel.Proofs.Direct.NicBar.Drain
