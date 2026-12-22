import Harness.Proofs.SaveFrame
import Harness.Proofs.ScheduleLoad
import Harness.Proofs.TrapExit

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

namespace Exchange
open Dispatch Trap Sched
open _root_.JobChannel.Harness (chunkMax)
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow)
variable {l : Nat}

theorem bankFlow {P : Word → Prop} (b : Bank r k) (fl : Flow r k l P)
    (sep : ∀ x, TableBytes c6iMetalLayout x → ¬ P x) : Bank r l := by
  refine ⟨fun x hx => fl.live x (.inl (by unfold schedulerByte at hx; omega)) (b.live x hx), ?_⟩
  intro r0 hr0
  exact (b.tables r0 hr0).of_agree fun x hx => fl.frame x (.inr (.inl hx)) (sep x hx)

theorem bankUserLanded {P : Word → Prop} (b : Bank r k) (u : UserLanded r k l root P)
    (sep : ∀ x, TableBytes c6iMetalLayout x → ¬ P x) : Bank r l := by
  refine ⟨fun x hx => u.live x (.inl (by unfold schedulerByte at hx; omega)) (b.live x hx), ?_⟩
  intro r0 hr0
  exact (b.tables r0 hr0).of_agree fun x hx => u.frame x (.inr (.inl hx)) (sep x hx)

theorem sysretHWOfKept (h : SysretHW (stage r k)) (c : KeptControls (stage r k) (stage r l)) :
    SysretHW (stage r l) :=
  ⟨c.2 ▸ h.sce, c.1.cr4 ▸ h.la57, c.1.cr4 ▸ h.cet⟩

theorem tableBytes_bounds {x : Word} (hx : TableBytes c6iMetalLayout x) :
    0x1a00000 ≤ x.toNat ∧ x.toNat < 0x21a00000 := by
  have h1 := hx.1
  have h2 := hx.2
  have hbase : c6iMetalLayout.pageTables.base.toNat = 0x1a00000 := by decide
  have hsize : c6iMetalLayout.pageTables.size = 0x20000000 := by decide
  omega

theorem bankStackBacked (b : Bank r k) : StackBacked (M r k) :=
  fun x hlo hhi => b.live x (.inr (by omega))

theorem bankCurSlotBacked (b : Bank r k) : Backed (M r k) curSlotAddr 4 := by
  have w := b.wr (a := curSlotAddr) (n := 4) (.inl (by decide))
  rw [stage_ram] at w; exact w.toBacked

theorem bankTfBacked (b : Bank r k) : TfBacked (M r k) kstackTf := by
  refine ⟨by decide, by decide, fun i hi => ?_⟩
  have hbase : kstackTf.toNat = 0x123ff50 := rfl
  have hpos : (kstackTf + num (8 * i)).toNat = 0x123ff50 + 8 * i := by
    unfold num; rw [Pipes.small_add (by omega), hbase]
  have w := b.wr (a := kstackTf + num (8 * i)) (n := 8) (.inr (by have := stackFloor_max; omega))
  rw [stage_ram] at w; exact w.toBacked

theorem bankProcTfWritable (b : Bank r k) (s : Slot) : ProcTfWritable (M r k) s := by
  intro i hi
  have wi := tfWord_val s hi
  have fb := tfBase_val s
  have sl := s.isLt
  have w := b.wr (a := tfWord s i) (n := 8) (.inl (by omega))
  rwa [stage_ram] at w

theorem bankStateWritable (b : Bank r k) (s : Slot) : Writable (M r k) (stateAddr s) 4 := by
  have sb := stateAddr_val s
  have sl := s.isLt
  have w := b.wr (a := stateAddr s) (n := 4) (.inl (by omega))
  rwa [stage_ram] at w

theorem bankTfWordBacked (b : Bank r k) (s : Slot) (i : Nat) (hi : i < 22) :
    Backed (M r k) (tfWord s i) 8 :=
  (bankProcTfWritable b s i hi).toBacked

theorem room_kstack : Room 0x123ff48 280 := ⟨by decide, by decide⟩
theorem dest_kstack : Dest 0x123ff48 kstackTf := ⟨by decide, by decide⟩

theorem tfWord_eq_row (s : Slot) {i : Nat} (hi : i < 22) : tfWord s i = row s i := by
  apply BitVec.eq_of_toNat_eq
  have fb := tfBase_val s
  rw [tfWord_val s hi, rowNat s hi]; omega

theorem stateAddr_eq_field (s : Slot) : stateAddr s = field s 688 := by
  apply BitVec.eq_of_toNat_eq
  rw [stateAddr_val s, fieldNat s (by decide)]; omega

theorem curSlot_of_key (s : Slot) (h : D r k 0x20d1f0 32 = key (some s)) :
    ramReadU32 (M r k) curSlotAddr = s.val.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hb := Pipes.bits (M r k) curSlotAddr
  have h' : memLoad (M r k) 0x20d1f0 32 = key (some s) := h
  change (ramReadU32 (M r k) curSlotAddr).toNat = s.val.toUInt32.toNat
  rw [hb, show curSlotAddr = (0x20d1f0 : Word) from rfl, h']
  have sl := s.isLt
  simp [key, Nat.toUInt32, Nat.mod_eq_of_lt (by omega : s.val < 2^32)]

theorem flowToTrail {P : Word → Prop} {A : Nat → Prop} (fl : Flow r k l P)
    (inc : ∀ x : Word, P x → A x.toNat) : Trail r k l A :=
  ⟨fl.order, fl.quiet,
   fun j lo hi x xlo miss => fl.tick j lo hi x xlo (mt (inc x) miss),
   fun x hx miss => fl.frame x hx (mt (inc x) miss),
   KeptControls.ofFixed fl.fixed⟩

theorem stationaryOfPipeEq {step : Nat}
    (h : ∀ x : Word, 0x212960 ≤ x.toNat → x.toNat < 0x222ae0 →
      (r.state (step + 1)).cpu.external[x]? = (r.state step).cpu.external[x]?)
    (e : Harness.Pipe) : Pipes.Stationary r step e := by
  have bd : 0x212960 ≤ (Pipes.base e).toNat ∧ (Pipes.base e).toNat + 4120 ≤ 0x222ae0 := by
    cases e <;> decide
  have count := Pipes.countVal e
  have hbyte (p : Word) (hlo : 0x212960 ≤ p.toNat) (hhi : p.toNat < 0x222ae0) :
      ramReadByte (r.state (step + 1)).cpu.external p = ramReadByte (r.state step).cpu.external p :=
    congrArg (fun o : Option UInt8 => o.getD 0) (h p hlo hhi)
  have hword (p : Word) (hlo : 0x212960 ≤ p.toNat) (hhi : p.toNat + 4 ≤ 0x222ae0) :
      ramReadU32 (r.state (step + 1)).cpu.external p = ramReadU32 (r.state step).cpu.external p :=
    Pipes.word_congr fun i hi => hbyte _ (by rw [Pipes.small_add (by omega)]; omega)
      (by rw [Pipes.small_add (by omega)]; omega)
  constructor
  · exact congrArg (fun w : UInt32 => w == 1) (hword (Pipes.base e) (by omega) (by omega))
  · exact congrArg UInt32.toNat (hword (Pipes.base e + 16) (by omega) (by omega))
  · intro i hi
    have addr := Pipes.cellVal e hi
    unfold chunkMax at hi
    exact hbyte (Pipes.cell e i) (by omega) (by omega)

end Exchange
end JobChannel.HTTPS.Agent.Low
