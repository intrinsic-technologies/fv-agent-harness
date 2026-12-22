import Kernel.Proofs.NicExecLive
import Kernel.Proofs.Loop
import Kernel.Proofs.PlanHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def SafeJournal (xs : List (Addr × UInt8)) : Prop :=
  ∀ p v, (p,v) ∈ xs → ¬ Window 0x62a9c6 6 p ∧ ¬ Window 0x62a9d8 4 p

omit [Kernel.Proofs.NetworkConfig] in
theorem SafeJournal.nil : SafeJournal [] := fun _ _ h => by cases h

omit [Kernel.Proofs.NetworkConfig] in
theorem SafeJournal.store {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4) :
    SafeJournal (Write.store a v).journal := by
  intro p b mem
  obtain ⟨i,hi,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
  unfold Separate at mac flag
  simp only [BitVec.reduceToNat] at mac flag
  unfold Window
  rw [addr_sum _ _ (by omega)]
  omega

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c d : PlatformState} {i j n m : Nat} {o r : StepObs} {Q R : View → Prop}
variable {x : View} {pc : Addr} {op : Form}

omit [Kernel.Proofs.NetworkConfig] in
theorem SafeJournal.enter (h : Resume.Delivery w e sig i b d o) :
    SafeJournal (storesAt e (raiseSignal (sig i) b)) := by
  intro p v mem
  have hit := perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
    (by decide) (by decide) h.stores p v mem
  rw [InterruptFrame.inside] at hit
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem SafeJournal.leave (h : Resume.Restoration w e sig i b d c r) :
    SafeJournal (storesAt e (raiseSignal (sig (i+1)) d)) := by
  rw [h.stores]
  exact .nil

def Guarded (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i b c o => Quiet w e sig i b c o ∧ SafeJournal (storesAt e (raiseSignal (sig i) b))

theorem guardedIssue (site : Site pc op) (h : Live.Witness w e sig pc op i b c o)
    (hx : Matches x (view b)) (guard : op.guard x)
    (safe : ∀ sample, SafeJournal (op.eval x sample).write.journal) :
    Guarded w e sig i b c o := by
  refine ⟨.issue site h,?_⟩
  obtain ⟨t,issued,bus,_⟩ := h.issued
  rw [bus.stores,issued.raw.bus,(Write.log issued.allowed _).1]
  change SafeJournal (((op.eval (view b) (reading e sig op i b)).write.journal.reverse ++ []).reverse)
  rw [List.append_nil,List.reverse_reverse,(site.stable hx guard).2]
  exact safe _

inductive GuardCert : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → GuardCert 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} : Site pc op → x.pc = pc → op.guard x →
      (∀ sample, SafeJournal (op.eval x sample).write.journal) →
      (∀ sample, GuardCert n ((op.eval x sample).apply x) Q) → GuardCert (n+1) x Q

namespace GuardCert

omit [Kernel.Proofs.NetworkConfig] in
theorem cert (h : GuardCert n x Q) : Cert n x Q := by
  induction h with
  | done result => exact .done result
  | issue site ip g _ _ ih => exact .issue site ip g ih

omit [Kernel.Proofs.NetworkConfig] in
theorem bind (h : GuardCert n x Q) (next : ∀ y, Q y → GuardCert m y R) :
    GuardCert (n+m) x R := by
  induction h with
  | done result => rw [Nat.zero_add]; exact next _ result
  | issue site ip g safe _ ih =>
    rw [Nat.succ_add]
    exact .issue site ip g safe fun sample => ih sample next

omit [Kernel.Proofs.NetworkConfig] in
theorem weaken (h : GuardCert n x Q) (f : ∀ y, Q y → R y) : GuardCert n x R :=
  h.bind (m := 0) fun y hy => .done (f y hy)

omit [Kernel.Proofs.NetworkConfig] in
theorem atPc (eq : x.pc = pc) (p : GuardCert n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    GuardCert n x Q := by
  rw [← eq] at p
  exact p

omit [Kernel.Proofs.NetworkConfig] in
theorem call {d : BitVec 32} (site : Site pc (Form.call d)) (dest ret : Addr)
    (hd : pc+5+d.signExtend 64 = dest) (hf : pc+5 = ret) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (safe : Inside Workspace (x.sp-8) 8) (high : 0x62a9dc ≤ (x.sp-8).toNat)
    (cont : GuardCert n ⟨dest,x.put 4 (x.sp-8),x.flags,memStore x.ram (x.sp-8) ret⟩ Q) :
    GuardCert (n+1) x Q := by
  refine .issue site ip ⟨safe,?_⟩ (fun _ => ?_) (fun _ => ?_)
  · rw [ip,hd]; exact low
  · have bound := safe.1
    change SafeJournal (Write.store (x.sp-8) (x.pc+5)).journal
    apply SafeJournal.store <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega
  · change GuardCert n ⟨x.pc+5+d.signExtend 64,x.put 4 (x.sp-8),x.flags,
      memStore x.ram (x.sp-8) (x.pc+5)⟩ Q
    rw [ip,hd,hf]
    exact cont

omit [Kernel.Proofs.NetworkConfig] in
theorem jcc {cc : BitVec 4} {d : BitVec 8} (site : Site pc (Form.jcc cc d))
    (dest fall : Addr) (hd : pc+2+d.signExtend 64 = dest) (hf : pc+2 = fall) (low : dest.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : GuardCert n {x with pc := if condHolds cc (StatusFlags.ofRFLAGS x.flags) then
      dest else fall} Q) : GuardCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .nil) (fun _ => ?_)
  · change _ → (x.pc + 2 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]; exact fun _ => low
  · rw [← hd,← hf,← ip] at cont
    exact cont

end GuardCert

macro "guard_stores " "[" facts:term,* "]" : tactic => `(tactic|
  (first
    | exact SafeJournal.nil
    | (try simp only [$[$facts:term],*]
       apply SafeJournal.store
       all_goals first | decide +kernel | (unfold Separate; simp; omega))))

macro "guard_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine GuardCert.issue $site ?_ ?_ (fun _ => ?_) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_normalize; done)
   case refine_3 =>
     first | exact SafeJournal.nil
           | (try direct_normalize
              try direct_regs [Form.push,Form.call,Form.storeImm,$facts,*]
              guard_stores [$facts,*])
   all_goals try direct_normalize
   all_goals try direct_regs [Form.push,Form.call,Form.storeImm,$facts,*]))

private def GuardCursor (w : InitialWorld) (e : PlatformEnv) (Q : View → Prop) :
    Resume.Assertion Nat :=
  fun n _ b => Live.Ready w e b ∧ ∃ x, GuardCert n x Q ∧ Matches x (view b) ∧
    Frame (Resume.StableByte w) x.ram b.cpu.external

private theorem guardNormal :
    Resume.Normal e sig (Guarded w e sig) (Resume.Eligible sig) (GuardCursor w e Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i b ⟨h,x,proof,hx,fr⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site ip guard safe cont =>
    have raised := h.raise (sig i)
    have clear : ¬ Resume.Pending (raiseSignal (sig i) b) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    obtain ⟨c,o,step,post,carry⟩ :=
      Live.measure h site (hx.pc.trans ip) (site.stable hx guard).1 clear
    exact ⟨n,c,o,rfl,step.edge,guardedIssue site step hx guard safe,
      ⟨post,_,cont (reading e sig op i b),step.resultFrom site hx guard,
        stableResult site step hx guard fr⟩,carry⟩

private theorem guardPauses (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (Guarded w e sig) (Resume.Eligible sig) (GuardCursor w e Q)
      (fun n => n = 0) := by
  rintro n i b ⟨h,x,proof,hx,fr⟩ more go
  have ip : inText b.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have atSite : b.cpu.RIP = pc := hx.pc.trans hpc
      rw [atSite]
      exact site.bytes.1
  obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness h.cpu.world he h.cpu h.context ip
    h.precise h.dma h.bar go
  exact ⟨_,c,trip.trip.detour ⟨.enter h trip,.enter trip.trip.delivery⟩
    ⟨.leave trip,.leave trip.trip.restore⟩,
    ⟨h.resume trip,x,proof,hx.trans (Live.resumeMatches trip),fr.trans trip.trip.restore.frame⟩,
    trip.consumes⟩

theorem followGuard (he : EnvValid c6iMetalLayout e) (ready : Live.Ready w e b)
    (cert : GuardCert n (view b) Q) :
    Resume.PlanCost e sig (Guarded w e sig) n i b
      (fun _ c => Live.Ready w e c ∧ ∃ y, Q y ∧ Matches y (view c) ∧
        Frame (Resume.StableByte w) y.ram c.cpu.external) := by
  have start : GuardCursor w e Q n i b := ⟨ready,_,cert,.refl _,.refl _⟩
  refine .segment (Inv := GuardCursor w e Q) (G := Resume.Eligible sig) (Next := fun n m => n = m+1)
    (Done := fun n => n = 0) start guardNormal (guardPauses he) id
    (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,y,fin,matchY,fr⟩
  cases fin with
  | done result => exact ⟨post,y,result,matchY,fr⟩

end Kernel.Proofs.Direct.NicExec
