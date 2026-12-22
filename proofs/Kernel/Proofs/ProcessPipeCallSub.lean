import Kernel.Proofs.ProcessPipeCallConsume
import Kernel.Proofs.ProcessPipeCallOne

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
open Kernel.Proofs.Direct.ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop} {K : Addr → Prop}
  {J : Addr → UInt8 → Prop} {D : Addr → Prop} {x : View} {t n j : Nat}
  {b a c start : PlatformState} {o r : StepObs} {p : Fin 16}

structure ReadAvoid (K : Addr → Prop) (p : Fin 16) : Prop where
  nmi : ∀ q, K q → ¬ NmiFrameBytes awsInterruptProfile q
  head : ∀ i, i < 4 → ¬ K (Pipe.headAddr p + BitVec.ofNat 64 i)
  count : ∀ i, i < 4 → ¬ K (Pipe.countAddr p + BitVec.ofNat 64 i)

def ReadStore (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (p : Fin 16) : Check := fun t a c o =>
  Trap.Interruption w e sig t a c o ∨
    ((∃ D J, ∃ x : View, x.regs[12] = Pipe.countAddr p ∧
      (HighCert.TrapWitness D J w e sig t a c o x 0x20265b headOp ∨
       HighCert.TrapWitness D J w e sig t a c o x 0x202660 countOp)) ∧
      ∀ q, row q = p → Consume w e sig b t q)

abbrev ReadCheck (C : Prop) (K : Addr → Prop) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  CodeCheck (fun _ => False) J w e sig (WithRx (TameKcR C K e sig))

private theorem countTame (avoid : ReadAvoid K p)
    (h : HighCert.TrapWitness D J w e sig t a c o x 0x202660 countOp)
    (reg : x.regs[12] = Pipe.countAddr p) :
    TameKcR C K e sig t a c o := by
  have tame := StackCopy.tame_auto ip202660 rfl StackCopy.mxField_rfl
  refine ⟨⟨?_,h.mxKeeps tame.2⟩,fun _ => trap_readsDirect h ip202660⟩
  obtain ⟨_,issued,_⟩ := h.bus
  unfold StoresAvoid
  rw [issued.log]
  tame_regs [countOp,subMem32,reg]
  exact storeOK fun i hi => avoid.count i (by omega)

def SubResult (w : InitialWorld) (e : PlatformEnv) (start : PlatformState)
    (p : Fin 16) (n : Nat) (x : View) (c : PlatformState) : Prop :=
  ∃ y, AtStore (fun _ => False) w e start y c ∧ y.pc = 0x202664 ∧ y.regs = x.regs ∧
    y.ram = memStore x.ram (Pipe.countAddr p)
      (Pipe.count x.ram p - BitVec.ofNat 32 n)

def SubCheck (C : Prop) (K : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b : PlatformState) (p : Fin 16) (n : Nat) :
    Check := fun t a c o =>
  ReadCheck C K J w e sig t a c o ∧ (∀ q, row q = p → CountPath w e sig q n t a c o) ∧ ReadStore w e sig b p t a c o

theorem subPlan (avoid : ReadAvoid K p)
    (handler : Trap.Handler w e sig) (safe : Direct.HighCert.Protects w J)
    (head : ∀ q, row q = p → HeadStep w e sig q n j (traceWith e sig b j) (traceWith e sig b (j+1)) r)
    (atA : traceWith e sig b (j+1) = a) (cov : CoveredPrefix e sig b (j+1))
    (initial : AtStore (fun _ => False) w e start x a)
    (ip : x.pc = 0x202660) (reg : x.regs[12] = Pipe.countAddr p)
    (len : x.regs[3] = bump n) (le : n ≤ (Pipe.count x.ram p).toNat) :
    Resume.PlanCost e sig (SubCheck C K J w e sig b p n) 1 (j+1) a
      (fun _ c => SubResult w e start p n x c) := by
  have site : HighCert.Origin (fun _ => False) J x 0x202660 countOp := .direct ip202660
  have guard : countOp.guard x := by
    tame_regs [countOp,subMem32,reg]
    exact Pipe.count_inside _
  have tame := StackCopy.tame_auto ip202660 rfl StackCopy.mxField_rfl
  refine followStore (i := j+1) (Kc := TameKcR C K e sig)
    (P := fun t d c o => (∀ q, row q = p → CountPath w e sig q n t d c o) ∧ ReadStore w e sig b p t d c o)
    (R := fun _ c => SubResult w e start p n x c)
    handler safe Direct.HighCert.Policy.none site
    ((Direct.HighCert.Public.direct ip202660.stable).atView site.stable)
    ip guard tame.1 (by decide) initial
    (fun pause => ⟨TameKcR.pause pause avoid.nmi,(fun _ _ => .inl pause),.inl pause⟩) ?_
  intro k d c o path edge h post
  have sub : ∀ q, row q = p → CountStep w e sig q n k d c o := by
    rintro q rfl
    exact ⟨_,_,x,h,reg,len,le⟩
  obtain ⟨cov',atD,_⟩ := path.traced atA cov
  have atC := (edge.actual atD cov').2.1
  refine ⟨countTame avoid h reg,⟨(fun q hq => .inr (sub q hq)),
    .inr ⟨⟨_,_,x,reg,.inr h⟩,?_⟩⟩,_,post,?_,rfl,?_⟩
  · intro q hq
    refine .lower (o := o) (head q hq) ?_ ?_
    · rw [atA,atD]
      exact path
    · rw [atD,atC]
      exact sub q hq
  · change x.pc + 4 = _
    rw [ip]
    rfl
  · tame_regs [countOp,subMem32,reg,len,Pipe.narrow,Pipe.count]
    all_goals rfl

theorem subFuture (plan : Resume.PlanCost e sig (SubCheck C K J w e sig b p n) 1 j a
    (fun _ c => SubResult w e start p n x c)) :
    ∀ q, row q = p → CountPlan w e sig q n j a := by
  intro q hq
  refine ((plan.map (Q := CountPath w e sig q n)
    fun _ _ _ _ _ step => step.2.1 q hq).plan).weaken ?_
  rintro _ _ ⟨_,st,pc,_,_⟩
  exact ⟨st.same.pc.trans pc,st.ready.free⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
