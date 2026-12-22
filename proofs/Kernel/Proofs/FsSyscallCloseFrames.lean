import Kernel.Proofs.FsSyscallClosePlan
import Kernel.Proofs.FlowCertAssemblyPeerState
import Kernel.Proofs.RunServiceExit
import Kernel.Proofs.ScheduleRunHeld

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.SlotModel.SysTransition (OutsideCall GuardBytes)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (OutsideTable fixed_low fixed_high)
open Kernel.Proofs.Direct.Schedule (procTF_nat OutsideTF)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat field_workspace)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def Keep (i : Fin 16) (p : Addr) : Prop :=
  Inputs p ∧ OutsideCall i p ∧ Close.Fixed i 0x123ff18 56 p

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a d : PlatformState} {i v : Fin 16} {ip : Addr} {j k l : Nat} {p : Addr}

theorem keep_low (inp : Inputs p) (out : OutsideCall i p) (off : OutsideTable i p)
    (low : p.toNat < 0x211d60) : Keep i p :=
  ⟨inp,out,fixed_low room off low⟩

theorem keep_high (inp : Inputs p) (out : OutsideCall i p) (high : 0x123ff18 ≤ p.toNat) :
    Keep i p :=
  ⟨inp,out,fixed_high room (by have : (0x123ff18 : Addr).toNat = 0x123ff18 := rfl; omega)⟩

theorem keep_mid (inp : Inputs p) (out : OutsideCall i p) (lo : 0x629300 ≤ p.toNat)
    (hi : p.toNat + 56 < 0x123ff18) : Keep i p := by
  have := i.isLt
  have s : (0x123ff18 : Addr).toNat = 0x123ff18 := rfl
  exact ⟨inp,out,⟨.inl (by omega),.inr (by omega),
    fun q => .inr (by have := q.isLt; omega),.inr lo,fun q => .inr (by have := q.isLt; omega)⟩⟩

variable [Kernel.Proofs.NetworkConfig]

theorem CloseRun.keep (h : CloseRun w e sig b j i ip k a l d) :
    Frame (Keep i) (traceWith e sig b j).cpu.external d.cpu.external := by
  obtain ⟨_,_,x,y,_,_,fresh,hd,_,_,_,_,_,_,_,_,z,v,_,_,ex,ram,mz⟩ := h.route
  have fr1 : Frame (Keep i) (traceWith e sig b j).cpu.external (view a).ram :=
    h.entry.frame.mono fun _ hp => hp.1
  have fr2 : Frame (Keep i) (view a).ram y.ram := fresh.frame.mono fun _ hp => hp.2.1
  have push : x.ram = memStore y.ram 0x123ff10 y.regs[5] := by
    rw [hd.mem,SysTransition.pushed,fresh.spAt]; rfl
  have fr3 : Frame (Keep i) y.ram x.ram := by
    rw [push]
    intro p hp
    have st := hp.2.2.1
    have s : (0x123ff18 : Addr).toNat = 0x123ff18 := rfl
    apply (Linked.store_frame y.ram 0x123ff10 y.regs[5] (by decide)).outside
    simp only [outside_cons,outside_nil,BitVec.reduceToNat]
    omega
  have fr4 : Frame (Keep i) x.ram v.ram := (ex.frame room).mono fun _ hp => hp.2.2
  have fr5 : Frame (Keep i) v.ram z.ram := by
    rw [ram]
    have ra := SysTransition.rax_nat i
    have tf := procTF_nat i
    intro p hp
    have out := hp.2.1.1
    unfold OutsideTF Window at out
    rw [tf] at out
    apply (Linked.store_frame v.ram (SysTransition.raxCell i) (result x i) (by omega)).outside
    simp only [outside_cons,outside_nil]
    omega
  have fr6 : Frame (Keep i) z.ram (view d).ram := mz.mem.mono fun _ hp => hp.1
  exact fr1.trans (fr2.trans (fr3.trans (fr4.trans (fr5.trans fr6))))

theorem CloseRun.guards (h : CloseRun w e sig b j i ip k a l d) :
    Frame GuardBytes (traceWith e sig b j).cpu.external d.cpu.external := by
  apply h.keep.mono
  intro p hp
  have := i.isLt
  refine keep_low hp.input (hp.outside i) ?_ ?_
  · unfold OutsideTable
    rcases hp with cur | ⟨q,field⟩
    · unfold Window at cur; omega
    · unfold Window at field
      have := q.isLt
      by_cases lt : q.val ≤ i.val <;> omega
  · rcases hp with cur | ⟨q,field⟩
    · unfold Window at cur; omega
    · unfold Window at field
      have := q.isLt
      omega

theorem CloseRun.driver (h : CloseRun w e sig b j i ip k a l d) :
    Frame RunService.DriverWord (traceWith e sig b j).cpu.external d.cpu.external := by
  apply h.keep.mono
  intro p hp
  have rg := hp.range
  refine keep_mid hp.input ?_ (by omega) (by omega)
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem CloseRun.tables (h : CloseRun w e sig b j i ip k a l d) :
    Frame BootPT.area (traceWith e sig b j).cpu.external d.cpu.external := by
  apply h.keep.mono
  intro p hp
  have rg := hp
  unfold BootPT.area at rg
  refine keep_high (Direct.Inputs.tables hp) ?_ (by omega)
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem CloseRun.fx (h : CloseRun w e sig b j i ip k a l d) (v : Fin 16) :
    Frame (FxState.Save.region v) (traceWith e sig b j).cpu.external d.cpu.external := by
  apply h.keep.mono
  intro p hp
  unfold FxState.Save.region Window at hp
  rw [FxState.slot_nat] at hp
  have := i.isLt
  have := v.isLt
  refine keep_low (Workspace.input (.inl ⟨by omega,by omega⟩)) ?_ ?_ (by omega)
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases lt : i.val ≤ v.val <;> omega
  · unfold OutsideTable
    by_cases lt : v.val ≤ i.val <;> omega

theorem CloseRun.word (h : CloseRun w e sig b j i ip k a l d) (v : Fin 16) {off n : Nat}
    (lo : 688 ≤ off) (hi : off + n ≤ 776) :
    Frame (Window (fieldAddr v off).toNat n) (traceWith e sig b j).cpu.external d.cpu.external := by
  have rd := field_workspace v (off := off) (n := n) (by omega)
  apply h.keep.mono
  intro p hp
  have inp : Inputs p := .inl (rd.2.2 p hp.1 hp.2)
  have := i.isLt
  have := v.isLt
  unfold Window at hp
  rw [field_nat v (by omega : off ≤ 912)] at hp
  refine keep_low inp ?_ ?_ (by omega)
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases lt : i.val ≤ v.val <;> omega
  · unfold OutsideTable
    by_cases lt : v.val ≤ i.val <;> omega

theorem CloseRun.held (h : CloseRun w e sig b j i ip k a l d) (ne : v ≠ i) :
    Frame (Schedule.HeldBytes v) (traceWith e sig b j).cpu.external d.cpu.external := by
  apply h.keep.mono
  intro p hp
  have inp := hp.input
  have different : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have := i.isLt
  have := v.isLt
  rcases hp with pt | win
  · unfold BootPT.area at pt
    refine keep_high inp ?_ (by omega)
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  · unfold Window at win
    rw [procTF_nat] at win
    refine keep_low inp ?_ ?_ (by omega)
    · unfold OutsideCall OutsideTF Window
      rw [procTF_nat]
      omega
    · unfold OutsideTable
      by_cases lt : v.val ≤ i.val <;> omega

theorem CloseRun.control (h : CloseRun w e sig b j i ip k a l d) (v : Fin 16) (off : Nat)
    (word : off = 728 ∨ off = 736) :
    memLoad d.cpu.external (fieldAddr v off) 64 =
      memLoad (traceWith e sig b j).cpu.external (fieldAddr v off) 64 := by
  have rd := field_workspace v (off := off) (n := 8) (by omega)
  apply (h.word v (off := off) (n := 8) (by omega) (by omega)).load
  exact ⟨rd.1,rd.2.1,fun p lo hi => ⟨lo,hi⟩⟩

theorem CloseRun.owner (h : CloseRun w e sig b j i ip k a l d) :
    Schedule.owner d.cpu.external = Schedule.owner (traceWith e sig b j).cpu.external := by
  apply h.keep.load (n := 32)
  refine ⟨SlotModel.fpuOwner.1,SlotModel.fpuOwner.2.1,?_⟩
  intro p lo hi
  simp only [BitVec.reduceToNat] at lo hi
  have := i.isLt
  refine keep_low (SlotModel.fpuOwner.2.2 p lo hi).input ?_ ?_ (by omega)
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  · unfold OutsideTable
    omega

theorem CloseRun.mode (h : CloseRun w e sig b j i ip k a l d) (u : Fin 16) :
    memLoad d.cpu.external (Schedule.modeAddr u) 32 =
      memLoad (traceWith e sig b j).cpu.external (Schedule.modeAddr u) 32 := by
  apply h.keep.load
  have rd := Schedule.mode_inside u
  refine ⟨rd.1,rd.2.1,?_⟩
  intro p lo hi
  have := i.isLt
  have := u.isLt
  have inp := (rd.2.2 p lo hi).input
  rw [Schedule.mode_nat] at lo hi
  refine keep_low inp ?_ ?_ (by omega)
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases same : u.val = i.val <;> omega
  · unfold OutsideTable
    by_cases lt : u.val ≤ i.val <;> omega

theorem CloseRun.peers (h : CloseRun w e sig b j i ip k a l d)
    (old : Assembly.Slice.PeerState i (traceWith e sig b j)) : Assembly.Slice.PeerState i d := by
  refine old.transfer (h.owner.trans old.owned) ((h.mode i).trans old.mode)
    ⟨(h.control i 728 (.inl rfl)).trans old.active.root,?_,old.active.fx.frame (h.fx i)⟩ ?_
  · rw [h.control i 736 (.inr rfl)]
    exact old.active.fsLow
  · intro v ne
    exact ⟨h.held ne,h.fx v,fun off word => h.control v off word⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
