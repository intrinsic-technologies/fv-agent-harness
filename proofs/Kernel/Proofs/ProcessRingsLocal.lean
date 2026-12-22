import Kernel.Proofs.ProcessPipeCallConsume
import Kernel.Proofs.ProcessRingsEdge
import Kernel.Proofs.ProcessPipeVisitAnchor

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRings (RowEdge Quiet HeadSite PutAt RaiseAt ConsumeSite)
open Kernel.Proofs.Direct.ProcessPipeCall
open Kernel.Proofs.Direct.PrepCopy Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j u t : Nat} {a b c start prev : PlatformState} {o : StepObs}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {s : TraceStates}
  {p : ProcessView.Rings.Pipe} {q : Addr}

def RowsAt (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (t : Nat) : Prop :=
  ∀ k n, k+n = t → (traceWith e sig b k).cpu.CPL = 3 → (traceWith e sig b t).cpu.CPL ≠ 3 →
    ∀ p, ProcessView.Rings.live (traceWith e sig b) k p (n+1) →
      (Quiet (traceWith e sig b) (k+n) p ∧ ¬ HeadSite (traceWith e sig b) (k+n) p) ∨
      (ProcessPipeVisit.Anchor e sig b t ∧
        (PutAt (traceWith e sig b) (k+n) p ∨ RaiseAt (traceWith e sig b) (k+n) p ∨
          (ConsumeSite (traceWith e sig b) (k+n) ∧ ∃ w, Consume w e sig b (k+n) p)))

theorem RowsAt.edge (h : RowsAt e sig b t) :
  ∀ k n, k+n = t → (traceWith e sig b k).cpu.CPL = 3 → (traceWith e sig b t).cpu.CPL ≠ 3 →
    RowEdge (fun l r => ∃ w, Consume w e sig b l r) (traceWith e sig b) k n :=
  fun k n eq user kernel p live => (h k n eq user kernel p live).imp_right And.right

theorem RowsAt.user (h : (traceWith e sig b t).cpu.CPL = 3) : RowsAt e sig b t :=
  fun _ _ _ _ kernel => (kernel h).elim

def LocalRowEdge (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (j : Nat) (start : PlatformState) : Check := fun t a c _ =>
  ∀ b, traceWith e sig b j = start → CoveredPrefix e sig b j →
    ∀ k n, k+n = t → traceWith e sig b t = a → traceWith e sig b (t+1) = c →
      RowEdge (Consume w e sig b) (traceWith e sig b) k n

def WithRows (P : Check) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (j : Nat) (start : PlatformState) : Check := fun t a c o =>
  P t a c o ∧ LocalRowEdge w e sig j start t a c o

theorem LocalRowEdge.prior {P : Check} (h : LocalRowEdge w e sig j start t a c o)
    (pre : Span e sig P u prev j start) : LocalRowEdge w e sig u prev t a c o := by
  intro b actual cov
  obtain ⟨covered,here,_⟩ := pre.traced actual cov
  exact h b here covered

omit [Kernel.Proofs.NetworkConfig] in
theorem BootRows.park (hp : BootRows q) : ParkKeep q := by
  obtain ⟨i,h⟩ := hp
  exact .inr (.inr (.inr (.inr ⟨i,.inr h⟩)))

omit [Kernel.Proofs.NetworkConfig] in
theorem quiet_of_row (fr : Frame (BootRow p) (s t).cpu.external (s (t+1)).cpu.external) :
    Quiet s t p := by
  have head := Pipe.head_nat (row p)
  have cnt := Pipe.count_nat (row p)
  have dat := Pipe.data_nat (row p)
  have eq : (row p).val = p.val := rfl
  constructor
  · rw [countEq,countEq]
    apply congrArg BitVec.toNat
    refine fr.load (a := Pipe.countAddr (row p)) (n := 32) ⟨by omega,by omega,?_⟩
    intro a lo hi
    unfold BootRow Window
    omega
  · unfold ProcessRings.head
    rw [headEq,headEq]
    apply congrArg BitVec.toNat
    refine fr.load (a := Pipe.headAddr (row p)) (n := 32) ⟨by omega,by omega,?_⟩
    intro a lo hi
    unfold BootRow Window
    omega
  intro i hi
  have reduced : ((0 : BitVec 32).toNat + i) % 4096 = i := by
    change (0+i)%4096 = i
    rw [Nat.zero_add,Nat.mod_eq_of_lt hi]
  rw [← reduced,cellEq,cellEq]
  apply ProcessRings.readByte_frame fr
  unfold BootRow Window
  rw [Pipe.ring_nat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem quiet_of_rows (fr : Frame BootRows (s t).cpu.external (s (t+1)).cpu.external) :
    Quiet s t p :=
  quiet_of_row (fr.mono fun _ hp => ⟨p,hp⟩)

theorem RowsAt.frame (fr : Frame BootRows (traceWith e sig b t).cpu.external
    (traceWith e sig b (t+1)).cpu.external)
    (no : ∀ p, ¬ HeadSite (traceWith e sig b) t p) : RowsAt e sig b t := by
  rintro k n rfl _ _ p _
  exact .inl ⟨quiet_of_rows fr,no p⟩

theorem LocalRowEdge.actual
    (h : LocalRowEdge w e sig j start t (traceWith e sig b t) (traceWith e sig b (t+1)) o)
    (atStart : traceWith e sig b j = start) (cov : CoveredPrefix e sig b j)
    (src : ProcessPipeVisit.Anchor e sig b t) : RowsAt e sig b t := by
  intro k n eq _ _ p live
  rcases h b atStart cov k n eq rfl rfl p live with quiet | put | raise | ⟨site,read⟩
  · exact .inl quiet
  · exact .inr ⟨src,.inl put⟩
  · exact .inr ⟨src,.inr (.inl raise)⟩
  · exact .inr ⟨src,.inr (.inr ⟨site,w,read⟩)⟩

theorem head_logged (ready : Ready w e a)
    (clear : ¬ Resume.Pending (raiseSignal (sig t) a))
    (pc : a.cpu.RIP = 0x20265b)
    (ptr : a.cpu.GPR[12].toNat = (ProcessView.Rings.base p + 16).toNat) :
    ∃ q v, (q,v) ∈ storesAt e (raiseSignal (sig t) a) ∧ BootRow p q := by
  have reg : (view a).regs[12] = Pipe.countAddr (row p) := by
    apply BitVec.eq_of_toNat_eq
    rw [baseEq] at ptr
    exact ptr
  have site : Site a.cpu.RIP headOp := pc.symm ▸ ip20265b
  have guard : headOp.guard (view a) := by
    tame_regs [headOp,reg,Pipe.head_back]
    exact Pipe.head_inside _
  obtain ⟨_,_,_,_,_,_,_,_,issued,_⟩ :=
    SlotModel.ordinary (op := headOp) (sig := sig) (i := t) ready clear site guard
  have log := issued.log
  rw [log]
  have write : (headOp.eval (view a) (reading e sig headOp t a)).write =
      Write.store (Pipe.headAddr (row p)) ((view a).regs[0].setWidth 32) := by
    tame_regs [headOp,reg,Pipe.head_back]
  rw [write]
  refine ⟨Pipe.headAddr (row p) + BitVec.ofNat 64 0,storedByte ((view a).regs[0].setWidth 32) 0,
    (BusMemory.entry_iff _ _ _ _).mpr ⟨0,by decide,rfl,rfl⟩,?_⟩
  unfold BootRow Window
  have base := Pipe.head_nat (row p)
  rw [addr_sum (Pipe.headAddr (row p)) 0 (by omega)]
  have : (row p).val = p.val := rfl
  omega

theorem trap_noHead (h : HighCert.TrapSecure D J w e sig t (s t) (s (t+1)) o)
    (avoid : StoresAvoid BootRows e sig t (s t)) : ¬ HeadSite s t p := by
  rintro ⟨_,pc,reg,next⟩
  cases h with
  | pause irq => exact pauseNotStore irq (.inl ⟨pc,next⟩)
  | issue wit _ =>
    obtain ⟨q,v,mem,row⟩ := head_logged wit.ready.toReady wit.clear pc reg
    exact avoid q v mem ⟨p,row⟩

theorem LocalRowEdge.ofTrap (hw : valid w) (h : HighCert.TrapSecure D J w e sig t a c o)
    (avoid : StoresAvoid ParkKeep e sig t a) : LocalRowEdge w e sig j start t a c o := by
  rintro b _ _ k n rfl rfl rfl p _
  exact .inl ⟨quiet_of_rows ((trap_keep h hw avoid).mono fun _ hp => BootRows.park hp),
    trap_noHead h (fun q v mem hp => avoid q v mem (BootRows.park hp))⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
