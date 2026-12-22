import Kernel.Proofs.NicBarGroupCert
import Kernel.Proofs.NicBarPayloadPlan

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open EntryRestore.Nic.Link (Tail Early Sites Exit bad counter marked firstEarly secondEarly firstTail secondTail)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure GroupRoute (start pc test more stop : Addr) (op : UInt8) : Prop where
  code : ∃ p, Early start p test ∧ Sites p test pc (pc+11)
  payload : PayloadRoute pc more op
  tail : ∃ d, Tail (pc+5) (pc+11) test more stop op d
  distinct : pc ≠ test

theorem firstGroup : GroupRoute 0x209227 0x209256 0x209212 0x209217 0x20926f 0xc3 :=
  ⟨⟨_,firstEarly,EntryRestore.Nic.Link.first⟩,firstPayload,⟨_,firstTail⟩,by decide⟩

theorem secondGroup : GroupRoute 0x20936f 0x20939e 0x20935a 0x20935f 0x2093c6 0xc0 :=
  ⟨⟨_,secondEarly,EntryRestore.Nic.Link.second⟩,secondPayload,⟨_,secondTail⟩,by decide⟩

structure GroupInput (start : Addr) (op : UInt8) (h : Nat) (up : Bool) (x : PlatformState) : Prop where
  ip : x.cpu.RIP = start
  bp : x.cpu.GPR[5] = 0x123ffd0
  count : x.cpu.GPR[counter op].toNat = h
  base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase
  index : x.cpu.GPR[7].toNat = h%16
  state : EventState h up x
  used : h < x.nic.dev.ctrl.produced
  group : x.cpu.GPR[9].toNat = (ramReadU16 x.cpu.external (eventDst h)).toNat
  flags : (x.cpu.GPR[8].setWidth 8).toNat =
    (ramReadByte x.cpu.external (eventDst h + 4)).toNat

structure GroupChoice (pc test : Addr) (op : UInt8) (h : Nat) (up : Bool)
    (x y : PlatformState) : Prop where
  keep : KeepsRegs [2,6,7,8] x.cpu.GPR y.cpu.GPR
  si : y.cpu.GPR[6] = 0
  dx : y.cpu.GPR[2] = 1
  route : (y.cpu.RIP = test ∧ y.cpu.GPR[7] = x.cpu.GPR[7]) ∨
    PayloadInput pc op h up y ∨
    (y.cpu.RIP = (pc+11 : Addr) ∧ y.cpu.GPR[7] = x.cpu.GPR[7] ∧
      ramReadU16 y.cpu.external (eventDst h) ≠ 0 ∧ EventState (h+1) up y)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {start pc test more stop : Addr} {op : UInt8} {h i j : Nat} {up : Bool}
  {x y : PlatformState} {v : View}

theorem GroupInput.owner (a : GroupInput start op h up x) (good : ¬ bad x.cpu.GPR) :
    ramReadByte x.cpu.external (eventDst h + 4) = (eventPhase h).toUInt8 := by
  have phase := a.state.ring.owner.mpr a.used
  unfold bad at good
  rw [a.flags] at good
  apply UInt8.toNat_inj.mp
  change _ = eventPhase h % 256
  omega

private theorem groupKeep (out : Exit test pc (pc+11)
    {view x with regs := marked x.cpu.GPR} v) (mt : Matches v (view y)) :
    KeepsRegs [2,6,7,8] x.cpu.GPR y.cpu.GPR := by
  have eq : y.cpu.GPR = v.regs := mt.regs
  rw [eq]
  have prior : KeepsRegs [2,6,7,8] x.cpu.GPR (marked x.cpu.GPR) := by
    intro n hn free
    simp at free
    simp (disch := omega) only [marked,Vector.getElem_set_ne]
  exact prior.trans (out.keep.mono (by intro n hn; simp at hn ⊢; exact .inr hn))

theorem GroupRoute.classify (code : GroupRoute start pc test more stop op)
    (a : GroupInput start op h up x) (run : ControlRun h up e sig i x j y)
    (out : Exit test pc (pc+11) {view x with regs := marked x.cpu.GPR} v)
    (reject : bad x.cpu.GPR → v.pc = test) (mt : Matches v (view y)) :
    GroupChoice pc test op h up x y := by
  have keep := groupKeep out mt
  have regs : y.cpu.GPR = v.regs := mt.regs
  have si : y.cpu.GPR[6] = 0 := by rw [regs,out.si]
  refine ⟨keep,si,by rw [regs,out.dx],?_⟩
  have same (idx : v.regs[7] = (marked x.cpu.GPR)[7]) : y.cpu.GPR[7] = x.cpu.GPR[7] := by
    rw [regs,idx]
    simp [marked]
  obtain ⟨flags,group⟩ := run.header a.state a.used
  have val : v.regs[9].toNat = (ramReadU16 y.cpu.external (eventDst h)).toNat := by
    rw [group,← a.group,out.group]
    change (marked x.cpu.GPR)[9].toNat = _
    simp [marked]
  rcases out.route with ⟨ip,idx⟩|⟨_,_,(⟨ip,z,scale⟩|⟨ip,nz,idx⟩)⟩
  · exact .inl ⟨mt.pc.trans ip,same idx⟩
  · have good := a.owner (fun badByte => code.distinct (ip.symm.trans (reject badByte)))
    refine .inr (.inl ⟨mt.pc.trans ip,(keep 5 (by decide) (by decide)).trans a.bp,si,?_,
      (keep 15 (by decide) (by decide)).trans a.base,?_,run.state,?_,flags.trans good⟩)
    · have off : (counter op).val ∉ [2,6,7,8] := by
        rcases code.payload.which with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
      exact (congrArg BitVec.toNat (keep _ (counter op).isLt off)).trans a.count
    · rw [regs,scale]
      change 64*(marked x.cpu.GPR)[7].toNat = _
      simp [marked,a.index]
    · apply UInt16.toNat_inj.mp
      rw [← val,z]
      rfl
  · have other : ramReadU16 y.cpu.external (eventDst h) ≠ 0 := by
      intro zero
      apply nz
      apply BitVec.eq_of_toNat_eq
      rw [val,zero]
      rfl
    exact .inr (.inr ⟨mt.pc.trans ip,same idx,other,run.state.nonlink (run.slot a.used).1 other⟩)

end Kernel.Proofs.Direct.NicBar
