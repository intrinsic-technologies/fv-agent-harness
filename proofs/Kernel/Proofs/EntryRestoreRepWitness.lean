import Kernel.Proofs.EntryRestoreRepLoop
import Kernel.Proofs.EntryRestoreRepPair
import Kernel.Proofs.BootContinuationAttempt
import Kernel.Proofs.LoaderSpanMemory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore.Rep.Wipe
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.PageTable
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {j : Wipe} {i k start : Nat} {w : InitialWorld} {e : PlatformEnv}
  {a b c : PlatformState} {o : StepObs} {sig : SignalSchedule}

structure Witness (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (j : Wipe)
    (i k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  cur : Cursor j i a
  ready : Live.Ready w e (normalized a)
  clear : ¬ Resume.Pending (raiseSignal (sig k) a)
  tracked : Live.Tracked w e sig k a c o
  svc : Nmi.LiveServiced w e (raiseSignal (sig k) a) (j.postCpu i e (raiseSignal (sig k) a)) c o

namespace Witness
variable (h : Witness w e sig j i k a c o)
include h

theorem ring : a.cpu.CPL = 0 := h.ready.cpu.core.priv

theorem raised : Live.Ready w e (normalized (raiseSignal (sig k) a)) := by
  rw [normalize_raise]
  exact h.ready.raise _

theorem step : BusStep e (raiseSignal (sig k) a) (j.postCpu i e (raiseSignal (sig k) a)) :=
  (h.cur.raise _).issue h.raised h.clear

theorem result :
    complete e (raiseSignal (sig k) a) (j.postCpu i e (raiseSignal (sig k) a)) = (c,o) := by
  obtain ⟨after,obs⟩ := PlatformStepResult.next.inj (h.step.retire.symm.trans h.svc.exactStep)
  rw [← after,← obs]

theorem offStack (p : Addr) (v : UInt8) (hit : (p,v) ∈ storesAt e (raiseSignal (sig k) a)) :
    ¬ awsInterruptProfile.nmiStack.contains p := by
  rw [(h.cur.raise _).journal h.raised h.clear] at hit
  obtain ⟨u,hu,rfl,_⟩ := (BusMemory.entry_iff _ _ _ _).mp hit
  have lim := bounds (byte h.cur.left u hu)
  change ¬ (0x1208000 ≤ _ ∧ _ < 0x1209000)
  omega

theorem frame :
    Frame (fun p => ¬ j.area p) a.cpu.external
      (j.postCpu i e (raiseSignal (sig k) a)).external.ram := by
  rw [← (raised_fields (sig k) a).2.2.2.2.1]
  exact (h.cur.raise _).frame e

theorem bar :
    Frame a.nic.cfg.bar0Range.contains a.cpu.external
      (j.postCpu i e (raiseSignal (sig k) a)).external.ram := by
  apply h.frame.mono
  intro p hp hit
  apply (separated hit h.ready.cpu.world).2.2.1
  left
  have hb : a.nic.cfg.mmioBase = w.nicMmioBase := h.ready.bar
  rw [← hb]
  exact hp

theorem modelReplay : BootPair.ModelReplay w e sig k a := by
  intro s source start model J x ctx
  obtain ⟨u,step,pair,mmio⟩ := Cursor.pair (ctx.rel.raise (sig k)) ctx.suffix
    (h.cur.raise (sig k)) h.raised h.clear
  exact .inr ⟨u,_,step,h.step,pair,fun _ => mmio⟩

end Witness

theorem Exit.zeroAt (h : Exit w e j b c) {p : Addr} (hp : j.area p) :
    peek c.cpu.external p = some 0 := by
  obtain ⟨u,hu,rfl⟩ := LoaderSpan.offset (a := j.base) (n := 8*j.count) hp
  have eq := h.zeroed u hu
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  exact eq

theorem Exit.bootStage (h : Exit w e .boot b c) :
    ramReadBytes c.cpu.external bootScratch.base bootScratch.size = Elf.littleEndianBytes 0 4096 := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [LoaderSpan.read_data,Elf.littleEndianBytes,List.toList_toArray]
  change (List.range 4096).map _ = _
  apply List.map_congr_left
  intro u hu
  have lt := List.mem_range.mp hu
  have hp : boot.area (bootScratch.base + BitVec.ofNat 64 u) := by
    have mem : bootScratch.contains (bootScratch.base + BitVec.ofNat 64 u) :=
      LoaderSpan.member (a := bootScratch.base) (n := 4096) (by decide) lt
    change 0x803000 ≤ _ ∧ _ < 0x804000 at mem
    rw [boot_area]
    omega
  change (peek c.cpu.external _).getD 0 = _
  rw [h.zeroAt hp,Nat.shiftRight_eq_div_pow,Nat.zero_div]
  rfl

theorem Inv.ordinary (h : Inv w e sig j start b i k a) (more : i ≠ j.count)
    (blocked : ¬ Resume.Eligible sig k a) :
    ∃ c o, Edge e sig k a c o ∧ Witness w e sig j i k a c o ∧
      Inv w e sig j start b (i+1) (k+1) c ∧ Resume.Carries sig k a c := by
  have run := h.running more
  have raised := run.ready.raise (sig k)
  rw [← normalize_raise] at raised
  have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
    fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
  obtain ⟨c,o,edge,tracked,_,svc,carry⟩ := run.cur.ordinary run.ready clear
  exact ⟨c,o,edge,⟨run.cur,run.ready,clear,tracked,svc⟩,h.advance more clear carry svc,carry⟩

end Kernel.Proofs.Direct.EntryRestore.Rep.Wipe
