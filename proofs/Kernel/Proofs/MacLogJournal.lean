import Kernel.Proofs.InterruptFrameMemory
import Kernel.Proofs.Certificate

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.MacLog
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {o : StepObs} {k : Nat} {m : Ram} {p : Addr} {v : UInt8}

open X86Proofs

abbrev Batch := List (Addr × UInt8)
abbrev Stores := Nat → Batch

def select (xs : Batch) (p : Addr) : Batch := xs.filter (fun item => item.1 == p)

variable {xs ys : Batch} {r t : Ram} {u z y : Uart.Bus}

omit [Kernel.Proofs.NetworkConfig] in
theorem select.append (xs ys : Batch) (p : Addr) :
    select (xs ++ ys) p = select xs p ++ select ys p := by
  unfold select
  rw [List.filter_append]

omit [Kernel.Proofs.NetworkConfig] in
theorem select.empty : select xs p = [] ↔ ∀ v, (p,v) ∉ xs := by
  constructor
  · intro h v hv
    have hin : (p,v) ∈ select xs p := List.mem_filter.mpr ⟨hv,by simp⟩
    rw [h] at hin
    contradiction
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨q,v⟩ mem
    obtain ⟨hv,eq⟩ := List.mem_filter.mp mem
    have heq : q = p := beq_iff_eq.mp eq
    exact h v (heq ▸ hv)

def replay (m : Ram) (xs : Batch) : Ram :=
  xs.foldl (fun r item => PhysicalMemory.write r item.1 item.2) m

def Journal (m : Ram) (xs : Batch) (r : Ram) : Prop := r = replay m xs

omit [Kernel.Proofs.NetworkConfig] in
theorem Journal.nil (m : Ram) : Journal m [] m := rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Journal.append (h : Journal m xs r) (g : Journal r ys t) :
    Journal m (xs ++ ys) t := by
  unfold Journal replay at *
  rw [List.foldl_append,← h,g]

omit [Kernel.Proofs.NetworkConfig] in
theorem Journal.store (m : Ram) (p : Addr) {n : Nat} (v : BitVec n) :
    Journal m (BusMemory.entries p v) (memStore m p v) := by
  unfold Journal replay BusMemory.entries memStore
  rw [List.foldl_map]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem replay_eq (same : peek r p = peek m p) (xs : Batch) :
    peek (replay r xs) p = peek (replay m xs) p := by
  induction xs generalizing r m with
  | nil => exact same
  | cons item xs ih =>
    apply ih (m := PhysicalMemory.write m item.1 item.2)
      (r := PhysicalMemory.write r item.1 item.2)
    rw [peek_write,peek_write,same]

omit [Kernel.Proofs.NetworkConfig] in
theorem read_replay (m : Ram) (xs : Batch) (p : Addr) :
    peek (replay m xs) p = peek (replay m (select xs p)) p := by
  induction xs generalizing m with
  | nil => rfl
  | cons item xs ih =>
    obtain ⟨q,v⟩ := item
    by_cases eq : q = p
    · subst q
      have keep : select ((p,v)::xs) p = (p,v)::select xs p := by simp [select]
      rw [keep]
      exact ih (PhysicalMemory.write m p v)
    · have skip : select ((q,v)::xs) p = select xs p := by simp [select,eq]
      rw [skip]
      change peek (replay (PhysicalMemory.write m q v) xs) p = _
      rw [← ih m]
      exact replay_eq (by simp [peek_write,eq]) xs

def Generated (u y : Uart.Bus) : Prop :=
  ∃ xs, y.storesRev.reverse = u.storesRev.reverse ++ xs ∧ Journal u.ram xs y.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem Generated.empty (ram : y.ram = u.ram) (same : y.storesRev = u.storesRev) :
    Generated u y := ⟨[],by rw [same,List.append_nil],ram⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Generated.refl (u : Uart.Bus) : Generated u u := .empty rfl rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Generated.trans (h : Generated u y) (g : Generated y z) : Generated u z := by
  obtain ⟨xs,hx,hr⟩ := h
  obtain ⟨ys,hy,hs⟩ := g
  exact ⟨xs ++ ys,by rw [hy,hx,List.append_assoc],hr.append hs⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Generated.store (u : Uart.Bus) (p : Addr) {n : Nat} (v : BitVec n) :
    Generated u (memStore u p v) := by
  refine ⟨BusMemory.entries p v,?_,?_⟩
  · rw [BusMemory.stores,List.reverse_append,List.reverse_reverse]
  · rw [bus_store_ram]
    exact Journal.store _ _ _

omit [Kernel.Proofs.NetworkConfig] in
theorem Generated.effect (u : Uart.Bus) (d : Write) : Generated u (d.bus u) := by
  cases d with
  | none => exact .refl _
  | store p v => exact .store u p v

omit [Kernel.Proofs.NetworkConfig] in
theorem Generated.pushes (x : X86.State Ram) (u : Uart.Bus) :
    Generated u (InterruptFrame.pushed x u) := by
  unfold InterruptFrame.pushed
  refine Generated.trans ?_ (.store _ _ _)
  refine Generated.trans ?_ (.store _ _ _)
  refine Generated.trans ?_ (.store _ _ _)
  refine Generated.trans ?_ (.store _ _ _)
  exact .store _ _ _

def Replays (e : PlatformEnv) (a : PlatformState) : Prop :=
  ∃ r, retiredMemory e a = some r ∧ Journal a.cpu.external (storesAt e a) r

variable {t₀ : BusCpu} {d : Effect}

omit [Kernel.Proofs.NetworkConfig] in
theorem Replays.ofGenerated (step : BusStep e a t₀)
    (gen : Generated (input e a).external t₀.external) : Replays e a := by
  obtain ⟨xs,log,ram⟩ := gen
  refine ⟨_,step.ram,?_⟩
  rw [step.stores,log]
  exact ram

omit [Kernel.Proofs.NetworkConfig] in
theorem Replays.noStores (ret : retiredMemory e a = some a.cpu.external)
    (none : storesAt e a = []) : Replays e a := by
  refine ⟨_,ret,?_⟩
  rw [none]
  exact .nil _

omit [Kernel.Proofs.NetworkConfig] in
theorem Replays.unchanged (step : BusStep e a t₀)
    (eq : t₀.external = (input e a).external) : Replays e a :=
  .ofGenerated step (eq.symm ▸ Generated.refl _)

omit [Kernel.Proofs.NetworkConfig] in
theorem Replays.pushes (step : BusStep e a t₀) (x : X86.State Ram)
    (eq : t₀.external = InterruptFrame.pushed x (input e a).external) : Replays e a :=
  .ofGenerated step (eq.symm ▸ Generated.pushes _ _)

omit [Kernel.Proofs.NetworkConfig] in
theorem Replays.realizes (step : BusStep e a t₀) (raw : Realizes (input e a) t₀ d) :
    Replays e a :=
  .ofGenerated step (raw.bus.symm ▸ Generated.effect _ d.write)

theorem Replays.retired (ret : Retired w e a c d) : Replays e a := by
  refine ⟨_,ret.ram,?_⟩
  have mem : c.cpu.external = d.write.ram a.cpu.external := congrArg View.ram ret.result
  rw [mem,ret.log]
  cases d.write with
  | none => exact .nil _
  | store p v => exact .store _ p v

theorem Replays.ordinary (ord : Ordinary w e sig k a c o) :
    Replays e (raiseSignal (sig k) a) := by
  obtain ⟨_,_,_,ret,_⟩ := ord
  exact .retired ret

omit [Kernel.Proofs.NetworkConfig] in
theorem Replays.retires (cpu : Replays e a) : RetiresAt e a := by
  letI : Bindings := bindAt e a
  obtain ⟨_,ret,_⟩ := cpu
  unfold retiredMemory cpuStep Uart.runCpu at ret
  cases step : Uart.instruction a.cpu (e.uartStatus a.stepNum) with
  | none =>
    rw [step] at ret
    contradiction
  | some result =>
    cases result with
    | next t => exact ⟨_,_,BusStep.retire (e := e) (b := a) (t := t) step⟩
    | ended _ _ | failed _ _ =>
      rw [step] at ret
      contradiction

omit [Kernel.Proofs.NetworkConfig] in
theorem Replays.read (cpu : Replays e (raiseSignal (sig k) a))
    (edge : Edge e sig k a c o) (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : a.nic.cfg.mmioBase = w.nicMmioBase) (apart : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    peek c.cpu.external p =
      peek (replay a.cpu.external (select (storesAt e (raiseSignal (sig k) a)) p)) p := by
  obtain ⟨r,ret,jr⟩ := cpu
  have eq := congrArg NicState.cfg (raised_fields (sig k) a).1
  have frame := device_frame_on (P := fun q => ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w q) edge ret
    (eq.symm ▸ dma) (eq.symm ▸ bar) (fun _ sep => sep)
  have hp := frame p apart
  unfold Journal at jr
  rw [jr,(raised_fields (sig k) a).2.2.2.2.1] at hp
  exact hp.trans (read_replay _ _ _)

omit [Kernel.Proofs.NetworkConfig] in
theorem Replays.unchangedRead (cpu : Replays e (raiseSignal (sig k) a))
    (edge : Edge e sig k a c o) (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : a.nic.cfg.mmioBase = w.nicMmioBase) (apart : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (none : select (storesAt e (raiseSignal (sig k) a)) p = []) :
    peek c.cpu.external p = peek a.cpu.external p := by
  rw [cpu.read edge dma bar apart,none]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Replays.writtenRead (cpu : Replays e (raiseSignal (sig k) a))
    (edge : Edge e sig k a c o) (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : a.nic.cfg.mmioBase = w.nicMmioBase) (apart : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (one : select (storesAt e (raiseSignal (sig k) a)) p = [(p,v)]) :
    peek c.cpu.external p = some v := by
  rw [cpu.read edge dma bar apart,one]
  change peek (PhysicalMemory.write a.cpu.external p v) p = some v
  simp [peek_write]

end Kernel.Proofs.Direct.MacLog
