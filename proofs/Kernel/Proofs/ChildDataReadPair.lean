import Kernel.Proofs.ChildRowReadOne
import Kernel.Proofs.ChildRowSingleStores

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildData.Measured
open Kernel.Proofs.Direct.ChildRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
open Kernel.Proofs.Direct.ProcessPipeCall (headOp countOp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {start a c : PlatformState} {x : View} {n i j k : Nat} {p : Fin 16} {o : StepObs}
  {J : Addr → UInt8 → Prop} {C : Prop} {K : Addr → Prop} {test : CopyGuard.Caller.Test}

def PairCheck (C : Prop) (K : Addr → Prop) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p : Fin 16) (j : Nat) (start : PlatformState) (m : Ram) : Check := fun t a c o =>
  CommitCheck C K J w e sig p j start t a c o ∧ SingleStep m t a c o

variable {m : Ram}

private theorem readCount
    (avoid : ReadAvoid K p) (handler : Trap.Handler w e sig)
    (safe : Direct.HighCert.Protects w J)
    (outside : ∀ {t : Nat} {y : PlatformState}, StackCopy.awayEntries y.cpu.RIP = true →
      test e sig t y)
    (earlier : ∀ b, traceWith e sig b j = start → CoveredPrefix e sig b j →
      HeadStep w e sig p n k (traceWith e sig b k) (traceWith e sig b (k+1)) o ∧
      traceWith e sig b (k+1) = a ∧ CoveredPrefix e sig b (k+1))
    (initial : AtStore (fun _ => False) w e start x a)
    (ip : x.pc = 0x202660) (reg : x.regs[12] = Pipe.countAddr p)
    (len : x.regs[3] = bump n) (le : n ≤ (Pipe.count x.ram p).toNat)
    (ram : x.ram = memStore m (Pipe.headAddr p) (Pipe.newHead p n m))
    (initialLe : n ≤ (Pipe.count m p).toNat) :
    CopyGuard.Caller.PlanCost test e sig (fun t d f r =>
      CommitCheck C K J w e sig p j start t d f r ∧ SingleStep m t d f r ∧ CountPath w e sig p n t d f r)
      1 (k+1) a (fun _ f => SubResult w e start p n x f) := by
  refine readOne (P := fun t d f r => SingleStep m t d f r ∧ CountPath w e sig p n t d f r) avoid handler safe outside ip202660
    (StackCopy.tame_auto ip202660 rfl StackCopy.mxField_rfl) (by decide) ?_ initial ip
    ?_ ?_ (fun irq => ⟨SingleStep.pause irq,.inl irq⟩) ?_
  · intro v
    change StackCopy.awayEntries (x.pc+4) = true
    rw [ip]
    decide
  · tame_regs [countOp,subMem32,reg]
    exact Pipe.count_inside _
  · intro v
    tame_regs [countOp,subMem32,reg]
    exact storeOK fun i hi => avoid.count i (by omega)
  intro t d f r path edge h post
  have lower : CountStep w e sig p n t d f r := ⟨_,_,x,h,reg,len,le⟩
  refine ⟨ReadFacts.lower lower ?_,⟨SingleStep.storeCount h reg len ram initialLe,.inr lower⟩,_,post,?_,rfl,?_⟩
  · intro b here cov
    obtain ⟨head,atA,covered⟩ := earlier b here cov
    obtain ⟨next,atD,_⟩ := path.traced atA covered
    have atF := (edge.actual atD next).2.1
    refine .lower (o := r) head ?_ ?_
    · rw [atA,atD]
      exact path
    · rw [atD,atF]
      exact lower
  · change x.pc + 4 = _
    rw [ip]
    rfl
  · tame_regs [countOp,subMem32,reg,len,Pipe.narrow,Pipe.count]
    all_goals rfl

private theorem futureCount (plan : CopyGuard.Caller.PlanCost test e sig (fun t d f r =>
    CommitCheck C K J w e sig p j start t d f r ∧ SingleStep m t d f r ∧ CountPath w e sig p n t d f r)
    1 i a (fun _ f => SubResult w e start p n x f)) :
    CountPlan w e sig p n i a := by
  refine (Resume.PlanCost.map (Q := CountPath w e sig p n) plan
    (fun _ _ _ _ _ step => step.1.2.2)).plan.weaken ?_
  rintro _ _ ⟨_,st,pc,_,_⟩
  exact ⟨st.same.pc.trans pc,st.ready.free⟩

theorem readPair {U : Check}
    (avoid : ReadAvoid K p) (handler : Trap.Handler w e sig)
    (safe : Direct.HighCert.Protects w J)
    (outside : ∀ {t : Nat} {y : PlatformState}, StackCopy.awayEntries y.cpu.RIP = true →
      test e sig t y)
    (pre : Span e sig U j start i a)
    (initial : AtStore (fun _ => False) w e start x a)
    (ip : x.pc = 0x20265b) (reg : x.regs[12] = Pipe.countAddr p)
    (value : x.regs[0].setWidth 32 = Pipe.newHead p n x.ram)
    (len : x.regs[3] = bump n) (pos : 0 < n) (cap : n ≤ 4096)
    (le : n ≤ (Pipe.count x.ram p).toNat) :
    CopyGuard.Caller.PlanCost test e sig (PairCheck C K J w e sig p j start x.ram)
      2 i a (fun _ f => PairResult w e start p n x f) := by
  let tail : Resume.Post := fun t d =>
    CopyGuard.Caller.PlanCost test e sig (PairCheck C K J w e sig p j start x.ram)
      1 t d (fun _ f => PairResult w e start p n x f)
  refine CopyGuard.Caller.PlanCost.bind (n := 1) (m := 1) (R := tail) ?_ (fun next => next)
  refine CopyGuard.Caller.PlanCost.map
    (readOne (P := SingleStep x.ram) (C := C) (j := j) (R := tail) (i := i)
      avoid handler safe outside ip20265b
      (StackCopy.tame_auto ip20265b rfl StackCopy.mxField_rfl) (by decide) ?_
      initial ip ?_ ?_ (fun irq => SingleStep.pause irq) ?_) (fun _ _ _ _ _ step => step)
  · intro v
    change StackCopy.awayEntries (x.pc+5) = true
    rw [ip]
    decide
  · tame_regs [headOp,reg,Pipe.head_back]
    exact Pipe.head_inside _
  · intro v
    tame_regs [headOp,reg,Pipe.head_back]
    exact storeOK fun i hi => avoid.head i (by omega)
  intro k d f r path edge h post
  have head : HeadStep w e sig p n k d f r := ⟨_,_,x,h,reg,value,pos,le,cap⟩
  have earlier : ∀ b, traceWith e sig b j = start → CoveredPrefix e sig b j →
      HeadStep w e sig p n k (traceWith e sig b k) (traceWith e sig b (k+1)) r ∧
      traceWith e sig b (k+1) = f ∧ CoveredPrefix e sig b (k+1) := by
    intro b here cov
    obtain ⟨covA,atA,_⟩ := pre.traced here cov
    obtain ⟨covD,atD,_⟩ := path.traced atA covA
    obtain ⟨covF,atF,_⟩ := edge.actual atD covD
    exact ⟨by rw [atD,atF]; exact head,atF,covF⟩
  let y := (headOp.eval x (reading e sig headOp k d)).apply x
  have pc : y.pc = 0x202660 := by change x.pc + 5 = _; rw [ip]; rfl
  have ram : y.ram = memStore x.ram (Pipe.headAddr p) (Pipe.newHead p n x.ram) := by
    tame_regs [y,headOp,reg,Pipe.head_back,value]
  have keep : Pipe.count y.ram p = Pipe.count x.ram p := by
    unfold Pipe.count
    rw [ram,read_past _ _ _ _ _ (Pipe.headerSep p)]
  have plan := readCount (C := C) (x := y) (test := test) avoid handler safe outside
    earlier post pc reg len (by rw [keep]; exact le) ram le
  refine ⟨ReadFacts.head head ?_,SingleStep.storeHead h reg rfl,?_⟩
  · intro b here cov
    obtain ⟨actual,atF,_⟩ := earlier b here cov
    refine .head actual ?_
    rw [atF]
    exact futureCount plan
  refine CopyGuard.Caller.PlanCost.weaken
    (CopyGuard.Caller.PlanCost.map (Q := PairCheck C K J w e sig p j start x.ram) plan
      (fun _ _ _ _ _ step => ⟨step.1,step.2.1⟩)) ?_
  rintro _ _ ⟨z,out,last,regs,stored⟩
  refine ⟨z,out,last,regs,?_⟩
  rw [stored,keep,ram]
  rfl

end Kernel.Proofs.Direct.ChildData.Measured
