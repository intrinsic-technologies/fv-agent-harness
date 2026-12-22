import Kernel.Proofs.FxStateLive

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open FxState Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option backward.isDefEq.lazyWhnfCore false

private def address (i g : Fin 16) : Addr :=
  slot i + BitVec.ofNat 64 (160 + g.val*16)

private def low {σ : Type} (s : X86.State σ) (g : Fin 16) : BitVec 128 :=
  (s.ZMM[g.val]'(by omega)).extractLsb' 0 128

private theorem store (i g : Fin 16) (s : BusCpu) :
    Save.field i (20 + (g.val : Int)) s = .store (address i g) (low s g) := by
  finite_cases g <;> rfl

private theorem apart (i a g : Fin 16) (ne : a ≠ g) :
    Separate (address i a) 16 (address i g) 16 := by
  have := slot_bounds i
  unfold Separate address
  rw [addr_sum _ _ (by omega),addr_sum _ _ (by omega)]
  omega

private theorem stores (i g : Fin 16) (s : BusCpu) (m : Ram) (xs : List (Fin 16))
    (present : g ∈ xs ∨ memLoad m (address i g) 128 = low s g) :
    memLoad (Save.ram (xs.map fun a => Save.field i (20 + (a.val : Int)) s) m)
      (address i g) 128 = low s g := by
  induction xs generalizing m with
  | nil => exact present.resolve_left (by simp)
  | cons a xs ih =>
    rw [List.map_cons,store]
    apply ih (memStore m (address i a) (low s a))
    by_cases eq : a = g
    · subst a
      exact .inr (read_back m (address i g) (low s g) (by decide) (by decide))
    rcases present with h | h
    · exact .inl ((List.mem_cons.mp h).resolve_left (Ne.symm eq))
    right
    exact (read_past m (address i a) (low s a) (address i g) 128 (apart i a g eq)).trans h

theorem saveXmm (i g : Fin 16) (s : BusCpu) (m : Ram) :
    memLoad (saveRam s i m) (slot i + BitVec.ofNat 64 (160 + g.val*16)) 128 =
      (s.ZMM[g.val]'(by omega)).extractLsb' 0 128 := by
  have keys : Runtime.intRange 0 35 = Runtime.intRange 0 19 ++
      (List.finRange 16).map (fun g => 20 + (g.val : Int)) := by decide +kernel
  unfold saveRam Save.writes Save.ram
  rw [keys,List.map_append,List.map_map,List.foldl_append]
  exact stores i g s _ (List.finRange 16) (.inl (List.mem_finRange g))

theorem liveXmm [Kernel.Proofs.NetworkConfig] {w : Kernel.Spec.World.InitialWorld} {e : PlatformEnv}
    {sig : SignalSchedule} {k : Nat} {b c : PlatformState} {o : StepObs} {i : Fin 16}
    (h : SaveLive w e sig k b c o i) (g : Fin 16) :
    memLoad c.cpu.external (slot i + BitVec.ofNat 64 (160 + g.val*16)) 128 =
      (b.cpu.ZMM[g.val]'(by omega)).extractLsb' 0 128 := by
  have fr : Frame (Save.region i) (saveRam (input e b) i b.cpu.external) c.cpu.external :=
    h.region.mono fun _ hp => .inl (.inr (.inr (.inl (Save.region_workspace i hp))))
  exact (fr.load (n := 128) (Save.region_part i (160 + g.val*16) 16 (by omega))).trans
    (saveXmm i g (input e b) b.cpu.external)

end Kernel.Proofs.Direct.ProcessSwitch
