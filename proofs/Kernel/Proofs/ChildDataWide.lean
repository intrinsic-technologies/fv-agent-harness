import Kernel.Proofs.ChildDataPair
import Kernel.Proofs.ChildDataHeaders
import Kernel.Proofs.ChildDataRows
import Kernel.Proofs.ChildDataEdge
import Kernel.Proofs.ChildRowLocal
import Kernel.Proofs.ChildKeepWideWrite
import Kernel.Proofs.FamilyVectorIOPlanSeg
import Kernel.Proofs.ProcessPipeCallWriteGuard

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
namespace Kernel.Proofs.Direct.ChildData.Wide
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open Kernel.Proofs.Direct.ProcessPipeCall (WriteResponse)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x : View} {a b c : PlatformState} {sp ret v : Addr} {n j t : Nat} {i p : Fin 16}
  {o : StepObs} {Q : View → Prop}

abbrev Track (w : InitialWorld) (i : Fin 16) :=
  SlotModel.HighCert.ATrackX w (i ≠ 0) ChildKeep.Wide.ParkKeep (fun _ => False)
    (SlotModel.HighCopy.PoolLog w)

def Phase (e : PlatformEnv) (sig : SignalSchedule) (x : View)
    (i : Fin 16) (sp ret : Addr) : Check := fun t a c o =>
  TameKcR (i ≠ 0) ChildKeep.Wide.ParkKeep e sig t a c o ∨
    TameKcR (i ≠ 0) (NonRow ParkKeep) e sig t a c o ∧
    Visit x i sp ret t a c o ∧
    ∃ p n m, Coupled p n m t a c o ∧ (PrepCopy.Pipe.count m p).toNat + n ≤ 4096

abbrev Code (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (x : View)
    (i : Fin 16) (sp ret : Addr) :=
  TrapCodeX (fun _ => False) (SlotModel.HighCopy.PoolLog w) w e sig (Phase e sig x i sp ret)

def Checks (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (j : Nat) (a : PlatformState) (i : Fin 16) (sp ret : Addr) : Check := fun t b c o =>
  ((SlotModel.VectorIO.SegCheck w e sig (i ≠ 0) (SlotModel.HighCopy.PoolLog w) j a t b c o ∧
    ChildRow.LocalRowEdge w e sig j a t b c o) ∧
    Frame ChildKeep.Headers b.cpu.external c.cpu.external) ∧
    Visit (view a) i sp ret t b c o

private theorem observe (hw : valid w) (effects : EffectRows)
    (edge : CodeCheck (fun _ => False) (SlotModel.HighCopy.PoolLog w) w e sig
      (WithRx (Phase e sig (view a) i sp ret)) t b c o) : Checks w e sig j a i sp ret t b c o := by
  have safe := edge.1.1.1
  rcases edge.1.2.1 with full | ⟨rest,visit,p,k,m,pair,room⟩
  · have frame := ChildKeep.Wide.ParkKeep.trap safe hw full.1.1
    have passive : TameKcR (i ≠ 0) ParkKeep e sig t b c o :=
      ⟨⟨fun _ _ mem hp => full.1.1 _ _ mem (.inl hp),full.1.2⟩,full.2⟩
    refine ⟨⟨⟨⟨⟨edge.1.1,ParkKeep.writeRows hw safe (.inl passive)⟩,edge.2⟩,
      ChildRow.LocalRowEdge.frame (ChildKeep.Wide.ParkKeep.frame frame)⟩,
      ChildKeep.Wide.ParkKeep.headers frame⟩,?_⟩
    rintro s rfl rfl q change
    exact (change (ChildRow.quietOfFrame (s := s) (t := t)
      (ChildKeep.Wide.ParkKeep.frame frame q)).cnt).elim
  exact ⟨⟨⟨⟨⟨edge.1.1,ParkKeep.writeRows hw safe (.inr ⟨rest,p,pair.2.rows room⟩)⟩,edge.2⟩,
    effects pair.1 room⟩,pair.1.headers⟩,visit⟩

private theorem fromTrack {z : View} (run : Track w i n z Q) : Code w e sig x i sp ret n z Q :=
  (ATrackX.trapCodeX run).mono fun h => .inl h

def Receipt (x : View) (i p : Fin 16) (sp ret : Addr) (y : View) : Prop :=
  LowReturn x i sp ret y ∧ WriteResponse x i p sp ret y

private theorem early (src : Source w i sp ret x)
    (run : Track w i n x (Receipt x i p sp ret)) :
    ∃ cost, 0 < cost ∧ Code w e sig x i sp ret cost x (Receipt x i p sp ret) :=
  ⟨n,SlotModel.DwordCompare.Write.ATrackTP.pos run.toP (fun out => RawPost.not_entry src (.inl out.1)),fromTrack run⟩

private theorem quick (src : Source w i sp ret x)
    (val : v = ebadf ∨ v = epipe ∨ v = 0 ∨ v = block)
    (c : SlotModel.StackCopy.SCertX n x (Quick x (sp+80) ret v))
    (ans : ∀ y : View, y.regs[0] = v → WriteResponse x i p sp ret y) :
    ∃ cost, 0 < cost ∧ Code w e sig x i sp ret cost x (Receipt x i p sp ret) :=
  early src ((SlotModel.HighCert.ATrackX.ofStack c ChildKeep.Wide.park_kstack).weaken fun y q =>
    ⟨.stop v val q,ans y q.ax⟩)

private theorem selectedCode (hw : valid w)
    (src : Source w i sp ret x) (path : PipePath i (sp+80) ret x p) :
    ∃ cost, 0 < cost ∧ Code w e sig x i sp ret cost x (Receipt x i p sp ret) := by
  by_cases no : readers x.ram p = 0
  · exact quick src (.inr (.inl rfl))
      (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.noReaders
        path no) fun _ eq => .broken no eq
  by_cases zero : x.regs[1] = 0
  · exact quick src (.inr (.inr (.inl rfl)))
      (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.zero
        path no zero) fun _ eq => .zero zero eq
  by_cases room : fits x p
  · rcases ChildKeep.Wide.stageFor (C := i ≠ 0) (path := true) hw id src.toInput
      (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.transfer
        path no zero room) with ⟨bad,m,run⟩ | ⟨ok,m,run⟩
    · exact early src (run.weaken fun _ q => ⟨.fail bad q,.denied bad q.out.ax⟩)
    refine ⟨m+((6+(7*count x.regs[1]+3))+4),by omega,
      TrapCodeX.bind (fromTrack run) ?_⟩
    intro y staged
    have enough : (PrepCopy.Pipe.count y.ram p).toNat + count x.regs[1] ≤ 4096 := by
      unfold fits at room
      rw [pipeCountEq] at room
      rw [(staged.header src.area p).2]
      exact room
    have pos := countPos zero
    have code := loopCode (w := w) (D := fun _ => False)
      (J := SlotModel.HighCopy.PoolLog w) (e := e) (sig := sig) (i ≠ 0) (ParkKeep.writeAvoid p)
      pos (by omega) staged.pc staged.bx staged.ptr
    refine TrapCodeX.bind (code.mono
      fun h => .inr ⟨h.1,visitStore path staged enough h.2.1,p,_,y.ram,h.2,enough⟩) ?_
    intro z done
    have tail := SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.Staged.pipeReturn
      staged src.toInput room done
    exact fromTrack ((SlotModel.HighCert.ATrackX.ofStack tail ChildKeep.Wide.park_kstack).weaken fun _ q =>
      ⟨.pipe p path no pos room ok q,.pushed pos q⟩)
  exact quick src (.inr (.inr (.inr rfl)))
    (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.blocked
      path no zero room) fun _ eq => .blocked room eq

private theorem invalid (src : Source w i sp ret x)
    (run : SlotModel.StackCopy.SCertX n x (Quick x (sp+80) ret ebadf)) :
    ∃ cost, 0 < cost ∧ Code w e sig x i sp ret cost x (RawPost w x i sp ret) := by
  have track : Track w i n x (RawPost w x i sp ret) :=
    (SlotModel.HighCert.ATrackX.ofStack run ChildKeep.Wide.park_kstack).weaken fun _ q =>
      .inl (.stop ebadf (.inl rfl) q)
  exact ⟨n,ATrackTP.pos track.toP (RawPost.not_entry src),fromTrack track⟩

private theorem handlerCode (hw : valid w)
    (src : Source w i sp ret x) :
    ∃ cost, 0 < cost ∧ Code w e sig x i sp ret cost x (RawPost w x i sp ret) := by
  by_cases high : 32 ≤ x.regs[6].toNat
  · exact invalid src
      (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.aboveLimit
        src.call high)
  let d : Fin 32 := ⟨x.regs[6].toNat,by omega⟩
  have fd : x.regs[6] = bump d.val := by simp [bump,d]
  by_cases ok : 0 < slotNumber x.ram i d ∧ slotNumber x.ram i d ≤ 128
  · let k : Fin 128 := ⟨slotNumber x.ram i d - 1,by omega⟩
    have slot : slotNumber x.ram i d = k.val+1 := (Nat.sub_add_cancel ok.1).symm
    by_cases file : ofKind x.ram k.val = 1
    · obtain ⟨m,track⟩ := ChildKeep.Wide.fileTrackFor (C := i ≠ 0) (k := k) (d := d) hw id src fd slot file
      exact ⟨m,ATrackTP.pos track.toP (RawPost.not_entry src),fromTrack track⟩
    by_cases pipe : ofKind x.ram k.val = 4
    · obtain ⟨p,obj,fit⟩ := activePipe src.tables.files src.tables.balanced src.tables.ends slot pipe
      have path : PipePath i (sp+80) ret x p := ⟨src.call,⟨d,k,fd,slot,pipe,obj⟩,fit⟩
      obtain ⟨m,pos,code⟩ := selectedCode (e := e) (sig := sig) hw src path
      exact ⟨m,pos,code.weaken fun _ answer => .inl answer.1⟩
    exact invalid src
      (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.wrongKind
        src.call fd slot file pipe)
  exact invalid src
    (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.invalidSlot
      src.call fd ok)

theorem handlerRows (effects : EffectRows)
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a : PlatformState} {i : Fin 16} {sp ret : Addr} {j : Nat}
    (he : EnvValid c6iMetalLayout e) (hw : valid w) (src : Source w i sp ret (view a))
    (ready : SlotModel.HighCert.Ready w e a) (seg : SlotModel.Trap.Segments a)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (Checks w e sig j a i sp ret) n j a
      (fun _ c => SlotModel.HighCert.TrapResult (fun _ => False) w e a
        (RawPost w (view a) i sp ret) c ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,pos,code⟩ := handlerCode (e := e) (sig := sig) hw src
  have plan := followCodeXK (i := j) code (SlotModel.Trap.handler he)
    ready seg (.refl _) (.refl _) (SlotModel.HighCopy.PoolLog.protects hw) Direct.HighCert.Policy.none trivial
    (fun irq => .inl (TameKcR.pause irq fun _ hp => hp.nmi)) kc
  exact ⟨n,pos,(plan.map (Q := Checks w e sig j a i sp ret)
    fun _ _ _ _ _ edge => observe hw effects edge).weaken fun h => ⟨h.1.2,h.2⟩⟩

end Kernel.Proofs.Direct.ChildData.Wide
