import Kernel.Proofs.ProcessSwitchFxWords

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open FxState
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 520000
set_option backward.isDefEq.lazyWhnfCore false

private def lane {σ : Type} (s : X86.State σ) (g : Fin 16) : BitVec 128 :=
  (s.ZMM[g.val]'(by omega)).extractLsb' 0 128

private theorem laneStep (s : BusCpu) (v : Operands) (a g : Fin 16)
    (before : g = a ∨ lane s g = v.xmm g.val) :
    lane (xmmStep v a.val s) g = v.xmm g.val := by
  have idx : (xmReg (a.val : Int)).val = a.val := by
    simp only [xmReg,Int.toNat_natCast,Nat.mod_eq_of_lt (show a.val < 32 by omega)]
  have bank : (xmmStep v a.val s).ZMM =
      Vector.set s.ZMM (xmReg a.val) (xmmMerge (v.xmm a.val) s.ZMM[xmReg a.val]) := rfl
  unfold lane
  rw [bank]
  by_cases eq : g = a
  · subst g
    have read := xmmMerge_setWidth (v.xmm a.val) s.ZMM[xmReg a.val]
    rw [BitVec.setWidth_eq_extractLsb' (by decide)] at read
    rw [Vector.getElem_set,ite_eq_left idx]
    exact read
  rw [Vector.getElem_set_ne _ _ (by omega)]
  exact before.resolve_left eq

private theorem lanes (s : BusCpu) (v : Operands) (g : Fin 16) (xs : List (Fin 16))
    (before : g ∈ xs ∨ lane s g = v.xmm g.val) :
    lane (xs.foldl (fun t a => xmmStep v (a.val : Int) t) s) g = v.xmm g.val := by
  induction xs generalizing s with
  | nil => exact before.resolve_left (by simp)
  | cons a xs ih =>
    apply ih (xmmStep v a.val s)
    by_cases later : g ∈ xs
    · exact .inl later
    exact .inr (laneStep s v a g (before.imp_left fun h => (List.mem_cons.mp h).resolve_right later))

private theorem allLanes (s : BusCpu) (v : Operands) (g : Fin 16) :
    lane (xmmResult v s) g = v.xmm g.val := by
  have keys : Runtime.intRange 0 15 =
      (List.finRange 16).map (fun j => (j.val : Int)) := by decide +kernel
  unfold xmmResult
  rw [keys,List.foldl_map]
  exact lanes s v g _ (.inl (List.mem_finRange g))

private theorem completeLane (s : BusCpu) (g : Fin 16) :
    lane (finishStep (finishDecoded false s)) g = lane s g := rfl

private theorem transferLane (s : BusCpu) (v : Operands) (g : Fin 16) :
    lane (transferResult v s) g = v.xmm g.val :=
  allLanes (tagged v (scalar v (afterLoads (probe s) 5))) v g

private theorem resultLane (s : BusCpu) (v : Operands) (g : Fin 16) :
    lane (restoreResult v s) g = v.xmm g.val :=
  (completeLane (transferResult v (transferInput s 4)) g).trans
    (transferLane (transferInput s 4) v g)

theorem restoreXmm (s : BusCpu) (i g : Fin 16) :
    ((slotResult s i).ZMM[g.val]'(by omega)).extractLsb' 0 128 =
      memLoad s.external.ram (slot i + BitVec.ofNat 64 (160 + g.val*16)) 128 := by
  have image := (slot_loaded s.external i).xmm g.val g.isLt
  have inside := slot_part i (160 + g.val * 16) 16 (by omega)
  exact (resultLane s (slotOperands s.external i) g).trans
    (image.symm.trans (BusMemory.load_ram _ _ _ inside.1))

theorem liveRestoreSimd [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k : Nat} {b c : PlatformState} {o : StepObs} {i : Fin 16}
    (h : SlotModel.Ready w e b) (clear : ¬ Resume.Pending (raiseSignal (sig k) b))
    (pc : b.cpu.RIP = 0x2074c0) (src : b.cpu.GPR[7] = slot i)
    (image : ValidSlot b.cpu.external i) (edge : Edge e sig k b c o) :
    c.cpu.MXCSR = memLoad b.cpu.external (slot i + 24) 32 ∧
    ∀ g : Fin 16, (c.cpu.ZMM[g.val]'(by omega)).extractLsb' 0 128 =
      memLoad b.cpu.external (slot i + BitVec.ofNat 64 (160 + g.val*16)) 128 := by
  let a := raiseSignal (sig k) b
  letI : Bindings := bindAt e a
  have ha := h.raise (sig k)
  have mem : a.cpu.external = b.cpu.external := (raised_fields (sig k) b).2.2.2.2.1
  have loc : a.cpu.RIP = 0x2074c0 := (congrArg View.pc (view_raise (sig k) b)).trans pc
  have arg : a.cpu.GPR = b.cpu.GPR := congrArg View.regs (view_raise (sig k) b)
  have source : a.cpu.GPR[7] = slot i := by rw [arg,src]
  have valid : ValidSlot a.cpu.external i := mem.symm ▸ image
  have cpu := ha.cpuInput clear
  have svc := (restore_issued cpu loc i source valid).service ha
  obtain ⟨_,_,_,mx,_⟩ := restore_slot cpu loc i source valid
  unfold Edge at edge
  rw [svc.exactStep] at edge
  cases edge
  rw [svc.cpu,← mem]
  exact ⟨mx, fun g => restoreXmm (input e a) i g⟩

end Kernel.Proofs.Direct.ProcessSwitch
