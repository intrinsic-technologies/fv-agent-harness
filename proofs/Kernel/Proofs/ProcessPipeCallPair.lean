import Kernel.Proofs.ProcessPipeCallSub

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
open Kernel.Proofs.Direct.ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop} {K : Addr → Prop}
  {J : Addr → UInt8 → Prop} {D : Addr → Prop} {x : View} {t n j : Nat}
  {b a c start : PlatformState} {o : StepObs} {p : Fin 16}

private theorem headTame (avoid : ReadAvoid K p)
    (h : HighCert.TrapWitness D J w e sig t a c o x 0x20265b headOp)
    (reg : x.regs[12] = Pipe.countAddr p) :
    TameKcR C K e sig t a c o := by
  have tame := StackCopy.tame_auto ip20265b rfl StackCopy.mxField_rfl
  refine ⟨⟨?_,h.mxKeeps tame.2⟩,fun _ => trap_readsDirect h ip20265b⟩
  obtain ⟨_,issued,_⟩ := h.bus
  unfold StoresAvoid
  rw [issued.log]
  tame_regs [headOp,reg,Pipe.head_back]
  exact storeOK fun i hi => avoid.head i (by omega)

def PairResult (w : InitialWorld) (e : PlatformEnv) (start : PlatformState)
    (p : Fin 16) (n : Nat) (x : View) (c : PlatformState) : Prop :=
  ∃ y, AtStore (fun _ => False) w e start y c ∧ y.pc = 0x202664 ∧ y.regs = x.regs ∧
    y.ram = Pipe.consumeRam p n x.ram

def PairCheck (C : Prop) (K : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b : PlatformState) (p : Fin 16) :
    Check := fun t a c o =>
  ReadCheck C K J w e sig t a c o ∧ ReadStore w e sig b p t a c o

theorem pairPlan (avoid : ReadAvoid K p)
    (handler : Trap.Handler w e sig) (safe : Direct.HighCert.Protects w J)
    (atA : traceWith e sig b j = a) (cov : CoveredPrefix e sig b j)
    (initial : AtStore (fun _ => False) w e start x a)
    (ip : x.pc = 0x20265b) (reg : x.regs[12] = Pipe.countAddr p)
    (value : x.regs[0].setWidth 32 = Pipe.newHead p n x.ram)
    (len : x.regs[3] = bump n) (pos : 0 < n) (cap : n ≤ 4096)
    (le : n ≤ (Pipe.count x.ram p).toNat) :
    Resume.PlanCost e sig (PairCheck C K J w e sig b p) 2 j a
      (fun _ c => PairResult w e start p n x c) := by
  have site : HighCert.Origin (fun _ => False) J x 0x20265b headOp := .direct ip20265b
  have guard : headOp.guard x := by
    tame_regs [headOp,reg,Pipe.head_back]
    exact Pipe.head_inside _
  have tame := StackCopy.tame_auto ip20265b rfl StackCopy.mxField_rfl
  let tail : Resume.Post := fun t d => Resume.PlanCost e sig (PairCheck C K J w e sig b p)
    1 t d (fun _ c => PairResult w e start p n x c)
  refine Resume.PlanCost.bind (n := 1) (m := 1) (R := tail) ?_ (fun next => next)
  refine followStore (i := j) (Kc := TameKcR C K e sig)
    (P := ReadStore w e sig b p) (R := tail) handler safe Direct.HighCert.Policy.none site
    ((Direct.HighCert.Public.direct ip20265b.stable).atView site.stable)
    ip guard tame.1 (by decide) initial
    (fun pause => ⟨TameKcR.pause pause avoid.nmi,.inl pause⟩) ?_
  intro k d c o path edge h post
  obtain ⟨covered,atD,_⟩ := path.traced atA cov
  obtain ⟨covered',atC,_⟩ := edge.actual atD covered
  have head : ∀ q, row q = p → HeadStep w e sig q n k (traceWith e sig b k) (traceWith e sig b (k+1)) o := by
    rintro q rfl
    rw [atD,atC]
    exact ⟨_,_,x,h,reg,value,pos,le,cap⟩
  let y := (headOp.eval x (reading e sig headOp k d)).apply x
  have pc : y.pc = 0x202660 := by change x.pc + 5 = _; rw [ip]; rfl
  have ram : y.ram =
      memStore x.ram (Pipe.headAddr p) (Pipe.newHead p n x.ram) := by
    tame_regs [y,headOp,reg,Pipe.head_back,value]
  have keep : Pipe.count y.ram p = Pipe.count x.ram p := by
    unfold Pipe.count
    rw [ram,read_past _ _ _ _ _ (Pipe.headerSep p)]
  have plan := subPlan (C := C) (x := y) avoid handler safe head atC covered' post pc reg len
    (by rw [keep]; exact le)
  have future := subFuture plan
  rw [← atC] at future
  refine ⟨headTame avoid h reg,.inr ⟨⟨_,_,x,reg,.inl h⟩,
    fun q hq => .head (head q hq) (future q hq)⟩,?_⟩
  refine (plan.map (Q := PairCheck C K J w e sig b p)
    (fun _ _ _ _ _ step => ⟨step.1,step.2.2⟩)).weaken ?_
  rintro _ _ ⟨z,out,last,regs,stored⟩
  refine ⟨z,out,last,regs,?_⟩
  rw [stored,keep,ram]
  rfl

end Kernel.Proofs.Direct.SlotModel.SysTransition
