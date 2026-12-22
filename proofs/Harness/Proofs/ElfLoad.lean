import Harness.Proofs.ElfChunk
import Harness.Proofs.ElfValidate

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.ElfExec
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Sched (R D M field area Trail Slot)
open _root_.JobChannel.HTTPS.Agent.Low.Channel
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add)

variable {root ret sp p q a x w : Word} {r : KernelRun} {k l u n : Nat} {s : Slot}

open _root_.JobChannel.HTTPS.Agent.Low.Direct (virtualAt stackBelow)
open Transfer (userByte homeOf userAt)
open Startup.Window (Span Present)
variable {m m' : Ram} {src dst buf hub off info : Word} {i j t depth : Nat}
variable {A B : Nat → Prop} {P : Word → Prop}

variable {f : Body .load} {file : FileData} {savedIndex : Word} {z : Prop}

theorem narrowLookup (g : LookupAccess f) (start : f.first ≤ k) :
    LookupAccess (nested f k) := by
  exact ⟨fun {_} lo => g.at207b96 (Nat.le_trans start lo),
    fun {_} lo => g.at207b9e (Nat.le_trans start lo),
    fun {_} lo => g.at207bb3 (Nat.le_trans start lo),
    fun {_} lo => g.at207bee (Nat.le_trans start lo),
    fun {_} lo => g.at207c83 (Nat.le_trans start lo),
    fun {_} lo => g.at207caf (Nat.le_trans start lo)⟩

theorem advance206354 (o : Ordinary r) (h : Reached r k root 0x206354) :
    R r (k+1) 3 = R r k 3 + 4096 := by
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20635b
      (add_r64_imm32_effect_step 0x206354 0x48 0xc3 0x1000 (by decide) rfl rfl)
      (add_r64_imm32_effect_exact 0x206354 0x48 0xc3 0x1000 (by decide) rfl rfl)
      h.pc b206354 rfl rfl
    exact (Fetched.regs edge o 3).trans e.writes

theorem advance206399 (o : Ordinary r) (h : Reached r k root 0x206399) :
    R r (k+1) 15 = R r k 15 + R r k 3 := by
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20639c
      (add_r64_r64_effect_step 0x206399 0x49 0xdf (by decide) rfl)
      (add_r64_r64_effect_exact 0x206399 0x49 0xdf (by decide) rfl)
      h.pc b206399 rfl rfl
    exact (Fetched.regs edge o 15).trans e.writes

theorem mapLoop (o : Ordinary f.r) (maps : UserMapPageCb f.r f.root)
    (g : LoadBodyAccess f depth file)
    (go2064cb : Within f savedIndex 0x2064cb z) (go206360 : Within f savedIndex 0x206360 z) :
    Within f savedIndex 0x206340 z := by
  refine segmentLoop (d := 3) (z := z) (p := 0x206340) ?_
  intro first start back
  let index := R f.r first 3
  have go206340 : Tracking f savedIndex 0x206340 3 index z := by
    intro j h tag
    have v := h.plain o g op206340 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+1) 0x206343 := v.1
    have tag := (v.2 3 (by decide)).trans tag
    have arg : R f.r (j+2) 6 = index :=
      (show Changed f.r (j+1) f.root 0x206346 6 (R f.r (j+1) 3) from
        mov64RRStep o h.dest 0x48 0xde (by decide) rfl b206343).val.trans tag
    have v := h.plain o g op206343 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+2) 0x206346 := v.1
    have tag := (v.2 3 (by decide)).trans tag
    have e : Pushed f.r (j+2) f.root 0x2053e0 (R f.r (j+2) 4-8) 0x20634b :=
      call o h.dest rfl (g.at206346 h.toPoint).1 0xfffff095 b206346 (by decide)
    have atCall := h.toPoint.invocation e (g.at206346 h.toPoint).2 (by decide)
    have bound : pageVA index :=
      ((show R f.r (j+2+1) 6 = index from (e.regs 6 (by decide)).trans arg) ▸
        (g.args206346 atCall).2.2)
    obtain ⟨j206346,h,keep⟩ := h.invoke g e (by decide)
      fun a b => pageRun maps b (g.args206346 a)
    have tag := (keep 3 (by decide) (by decide)).trans tag
    have v := h.plain o g op20634b rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j206346+1) 0x20634e := v.1
    have tag := (v.2 3 (by decide)).trans tag
    have v := h.plain o g op20634e rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j206346+2) (if cc (stage f.r (j206346+1)) 5 then 0x2064cb else 0x206354) := v.1
    have tag := (v.2 3 (by decide)).trans tag
    rcases segmentCases h with hit | h
    · exact go2064cb hit
    have value : R f.r (j206346+3) 3 = index+4096 :=
      (advance206354 o h.dest).trans (congrArg (·+4096) tag)
    have h : Segment f savedIndex (j206346+3) 0x20635b := (h.plain o g op206354 rfl (fun _ => trivial) (by decide)).1
    have u := h.plain o g op20635b rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j206346+4) 0x20635e := u.1
    have v := h.plain o g op20635e rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j206346+5) (if cc (stage f.r (j206346+4)) 2 then 0x206340 else 0x206360) := v.1
    rcases segmentCases h with hit | done
    · have eq : R f.r (j206346+5) 3 = index+4096 :=
        (v.2 3 (by decide)).trans ((u.2 3 (by decide)).trans value)
      unfold pageVA userSpan at bound
      exact back hit (counterAdvance eq (by decide) (by change index.toNat + 4096 < _; omega))
    exact go206360 done
  exact go206340 start rfl

theorem stopChunk (o : Ordinary f.r) (g : LoadBodyAccess f depth file)
    (h : Segment f savedIndex k 0x20639e) (ax : R f.r k 0 = 0) :
    Segment f savedIndex (k+2) 0x2064d3 := by
  have test : cc (stage f.r (k+1)) 4 = decide ((R f.r k 0).setWidth 8 = 0) :=
    (test8SelfStep o h.dest 0xc0 rfl (by decide) (by decide) rfl b20639e).2
  have first : Segment f savedIndex (k+1) 0x2063a0 :=
    (h.plain o g op20639e rfl (fun _ => trivial) (by decide)).1
  have next : Segment f savedIndex (k+2)
      (if cc (stage f.r (k+1)) 4 then 0x2064d3 else 0x2063a6) :=
    (first.plain o g op2063a0 rfl (fun _ => trivial) (by decide)).1
  rw [test,ax,ite_eq_left (by decide)] at next
  exact next

theorem chunkLoop (o : Ordinary f.r) (cb : RamfsReadCb f.r f.root depth file)
    (g : LoadBodyAccess f depth file)
    (go2064d3 : Within f savedIndex 0x2064d3 z) (go2064c3 : Within f savedIndex 0x2064c3 z) :
    Within f savedIndex 0x2063a6 z := by
  have go206454 : Within f savedIndex 0x206454 z := by
    intro j h
    have clear : Changed f.r j f.root 0x206456 0 0 :=
      xor32SelfStep o h.dest 0xc0 rfl rfl b206454
    have tag := clear.val
    have h : Segment f savedIndex (j+1) 0x206456 :=
      (h.plain o g op206454 rfl (fun _ => trivial) (by decide)).1
    have v := spill206456 o g h
    have h : Segment f savedIndex (j+1+1) 0x20645e := v.1
    have tag := (v.2 0 (by decide)).trans tag
    have v := h.plain o g op20645e rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+1+2) 0x20639e := v.1
    have tag := (v.2 0 (by decide)).trans tag
    exact go2064d3 (stopChunk o g h tag)
  have go206478 : Within f savedIndex 0x206478 z := by
    intro j h
    have clear : Changed f.r j f.root 0x20647a 0 0 :=
      xor32SelfStep o h.dest 0xc0 rfl rfl b206478
    have tag := clear.val
    have h : Segment f savedIndex (j+1) 0x20647a :=
      (h.plain o g op206478 rfl (fun _ => trivial) (by decide)).1
    have v := h.plain o g op20647a rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+1+1) 0x20639e := v.1
    have tag := (v.2 0 (by decide)).trans tag
    exact go2064d3 (stopChunk o g h tag)
  have go206470 : Within f savedIndex 0x206470 z := by
    intro j h
    have h : Segment f savedIndex (j+1) 0x206478 :=
      (spill206470 o g h).1
    exact go206478 h
  intro time h0
  refine segmentLoop (d := 15) (z := z) (p := 0x2063a6) ?_ h0
  intro first start back
  let index := R f.r first 15
  have go206399 : ∀ {j}, Segment f savedIndex j 0x206399 → R f.r j 15 = index →
      ChunkSize index (R f.r j 3) → z := by
    intro j h tag size
    have lim : ChunkSize (R f.r j 15) (R f.r j 3) := by rw [tag]; exact size
    have pos := advance206399 o h.dest
    have advance : index.toNat < (R f.r (j+1) 15).toNat := by
      rw [←tag]
      exact counterAdvance pos lim.1 lim.2
    have h : Segment f savedIndex (j+1) 0x20639c :=
      (h.plain o g op206399 rfl (fun _ => trivial) (by decide)).1
    have tag : R f.r (j+1) 15 = R f.r (j+1) 15 := rfl
    have v := h.plain o g op20639c rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+1+1) 0x20639e := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have v := h.plain o g op20639e rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+1+2) 0x2063a0 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have v := h.plain o g op2063a0 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+1+3) (if cc (stage f.r (j+1+2)) 4 then 0x2064d3 else 0x2063a6) := v.1
    have tag := (v.2 15 (by decide)).trans tag
    rcases segmentCases h with hit | h
    · exact go2064d3 hit
    exact back h (by change index.toNat < (reg _ _).toNat; rw [tag]; exact advance)
  have go206370 : ∀ {j}, Segment f savedIndex j 0x206370 → R f.r j 15 = index →
      ChunkSize index (R f.r j 13) → z := by
    intro j h tag size
    have v := h.plain o g op206370 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+1) 0x206373 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 13 (by decide))
    have v := h.plain o g op206373 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+2) 0x206377 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 13 (by decide))
    have v := h.plain o g op206377 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+3) 0x206381 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 13 (by decide))
    have v := h.plain o g op206381 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+4) 0x206385 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 13 (by decide))
    have v := h.plain o g op206385 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+5) 0x206388 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 13 (by decide))
    have v := h.plain o g op206388 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+6) 0x20638c := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 13 (by decide))
    have v := h.plain o g op20638c rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+7) 0x20638e := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 13 (by decide))
    have v := h.plain o g op20638e rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+8) 0x206391 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 13 (by decide))
    have e : Pushed f.r (j+8) f.root 0x206ef0 (R f.r (j+8) 4-8) 0x206396 :=
      call o h.dest rfl (g.at206391 h.toPoint).1 0xb5a b206391 (by decide)
    obtain ⟨j206391,h,keep⟩ := h.invoke g e (by decide)
      fun a b => zeroRun o b (g.args206391 a)
    have tag := (keep 15 (by decide) (by decide)).trans tag
    have size := size.move (keep 13 (by decide) (by decide))
    have arg : Changed f.r j206391 f.root 0x206399 3 (R f.r j206391 13) :=
      mov64RRStep o h.dest 0x4c 0xeb (by decide) rfl b206396
    have v := h.plain o g op206396 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j206391+1) 0x206399 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move arg.val
    exact go206399 h tag size
  have go20648d : ∀ {j}, Segment f savedIndex j 0x20648d → R f.r j 15 = index →
      ChunkSize index (R f.r j 3) → z := by
    intro j h tag size
    have v := h.plain o g op20648d rfl (fun _ => (g.at20648d h.toPoint)) (by decide)
    have h : Segment f savedIndex (j+1) 0x206491 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op206491 rfl (fun _ => (g.at206491 h.toPoint)) (by decide)
    have h : Segment f savedIndex (j+2) 0x206495 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op206495 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+3) 0x206498 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op206498 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+4) 0x20649c := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op20649c rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+5) 0x2064a6 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op2064a6 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+6) 0x2064a9 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op2064a9 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+7) 0x2064ac := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op2064ac rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+8) 0x2064b0 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op2064b0 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+9) 0x2064b3 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op2064b3 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+10) 0x2064b6 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op2064b6 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+11) 0x2064b9 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have e : Pushed f.r (j+11) f.root 0x206e60 (R f.r (j+11) 4-8) 0x2064be :=
      call o h.dest rfl (g.at2064b9 h.toPoint).1 0x9a2 b2064b9 (by decide)
    obtain ⟨j2064b9,h,keep⟩ := h.invoke g e (by decide)
      fun a b => memRun o b (g.args2064b9 a)
    have tag := (keep 15 (by decide) (by decide)).trans tag
    have size := size.move (keep 3 (by decide) (by decide))
    have v := h.plain o g op2064be rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2064b9+1) 0x206399 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    exact go206399 h tag size
  have go20647f : ∀ {j}, Segment f savedIndex j 0x20647f → R f.r j 15 = index →
      ChunkSize index (R f.r j 3) → z := by
    intro j h tag size
    have v := h.plain o g op20647f rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+1) 0x206481 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op206481 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+2) (if cc (stage f.r (j+1)) 4 then 0x20648d else 0x206483) := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    rcases segmentCases h with hit | h
    · exact go20648d hit tag size
    have v := spill206483 o g h
    have h : Segment f savedIndex (j+3) 0x20648b := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op20648b rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+4) 0x206478 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    exact go206478 h
  have go206415 : ∀ {j}, Segment f savedIndex j 0x206415 → R f.r j 15 = index →
      ChunkSize index (R f.r j 3) → z := by
    intro j h tag size
    have v := h.plain o g op206415 rfl (fun _ => (g.at206415 h.toPoint)) (by decide)
    have h : Segment f savedIndex (j+1) 0x206419 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op206419 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+2) 0x20641d := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op20641d rfl (fun _ => (g.at20641d h.toPoint)) (by decide)
    have h : Segment f savedIndex (j+3) 0x206421 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op206421 rfl (fun _ => (g.at206421 h.toPoint)) (by decide)
    have h : Segment f savedIndex (j+4) 0x206425 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op206425 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+5) 0x206428 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op206428 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+6) 0x20642b := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op20642b rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+7) 0x20642e := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op20642e rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+8) 0x206431 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op206431 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+9) 0x206433 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op206433 rfl (fun _ => (g.at206433 h.toPoint)) (by decide)
    have h : Segment f savedIndex (j+10) 0x206436 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op206436 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+11) (if cc (stage f.r (j+10)) 4 then 0x20647f else 0x206438) := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    rcases segmentCases h with hit | h
    · exact go20647f hit tag size
    have v := h.plain o g op206438 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+12) 0x20643a := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op20643a rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+13) (if cc (stage f.r (j+12)) 5 then 0x206454 else 0x20643c) := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    rcases segmentCases h with hit | h
    · exact go206454 hit
    have v := h.plain o g op20643c rfl (fun _ => (g.at20643c h.toPoint)) (by decide)
    have h : Segment f savedIndex (j+14) 0x206440 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op206440 rfl (fun _ => (g.at206440 h.toPoint)) (by decide)
    have h : Segment f savedIndex (j+15) 0x206443 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op206443 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+16) 0x206446 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have e : Pushed f.r (j+16) f.root 0x203380 (R f.r (j+16) 4-8) 0x20644b :=
      call o h.dest rfl (g.at206446 h.toPoint).1 0xffffcf35 b206446 (by decide)
    obtain ⟨j206446,h,keep⟩ := h.invoke g e (by decide)
      fun a b => fileRun cb b (g.args206446 a)
    have tag := (keep 15 (by decide) (by decide)).trans tag
    have size := size.move (keep 3 (by decide) (by decide))
    have v := h.plain o g op20644b rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j206446+1) 0x20644e := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op20644e rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j206446+2) (if cc (stage f.r (j206446+1)) 4 then 0x206399 else 0x206454) := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    rcases segmentCases h with hit | h
    · exact go206399 hit tag size
    exact go206454 h
  have go2063a6 : Tracking f savedIndex 0x2063a6 15 index z := by
    intro j h tag
    have v := h.plain o g op2063a6 rfl (fun _ => (g.at2063a6 h.toPoint)) (by decide)
    have h : Segment f savedIndex (j+1) 0x2063aa := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have remainder := memoryLeft o h.dest
    have offset : R f.r (j+1) 15 = index := tag
    have v := h.plain o g op2063aa rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+2) 0x2063ad := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have v := h.plain o g op2063ad rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+3) (if cc (stage f.r (j+2)) 6 then 0x2064c3 else 0x2063b3) := v.1
    have tag := (v.2 15 (by decide)).trans tag
    by_cases stop : cc (stage f.r (j+2)) 6 = true
    · rw [ite_eq_left stop] at h
      exact go2064c3 h
    rw [ite_eq_right stop] at h
    have size : ChunkSize index (R f.r (j+2) 14) := by
      rw [←offset]
      exact remainder stop
    have size := size.move (v.2 14 (by decide))
    have v := h.plain o g op2063b3 rfl (fun _ => (g.at2063b3 h.toPoint)) (by decide)
    have h : Segment f savedIndex (j+4) 0x2063b7 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 14 (by decide))
    have v := h.plain o g op2063b7 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+5) 0x2063bb := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 14 (by decide))
    have v := h.plain o g op2063bb rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+6) 0x2063be := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 14 (by decide))
    have v := h.plain o g op2063be rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j+7) 0x2063c1 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 14 (by decide))
    have e : Pushed f.r (j+7) f.root 0x2056b0 (R f.r (j+7) 4-8) 0x2063c6 :=
      call o h.dest rfl (g.at2063c1 h.toPoint).1 0xfffff2ea b2063c1 (by decide)
    obtain ⟨j2063c1,h,keep⟩ := h.invoke g e (by decide)
      fun a b => translateRun o (narrowLookup g.lookup a.path.order) b (g.args2063c1 a)
    have tag := (keep 15 (by decide) (by decide)).trans tag
    have size := size.move (keep 14 (by decide) (by decide))
    have v := h.plain o g op2063c6 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2063c1+1) 0x2063c9 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 14 (by decide))
    have v := h.plain o g op2063c9 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2063c1+2) (if cc (stage f.r (j2063c1+1)) 4 then 0x206470 else 0x2063cf) := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 14 (by decide))
    rcases segmentCases h with hit | h
    · exact go206470 hit
    have off := pageOffset o h.dest
    have v := h.plain o g op2063cf rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2063c1+3) 0x2063d5 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 14 (by decide))
    have page := pageLength o h.dest
    have v := h.plain o g op2063d5 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2063c1+4) 0x2063db := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 14 (by decide))
    have pos := pageLeft o h.dest page (by
      change (reg _ _).toNat < _
      rw [v.2 3 (by decide)]
      exact off)
    have v := h.plain o g op2063db rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2063c1+5) 0x2063de := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 14 (by decide))
    obtain ⟨same,cmp⟩ := cmp64RRStep o h.dest 0x4d 0xf5 (by decide) rfl b2063de
    have v := h.plain o g op2063de rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2063c1+6) 0x2063e1 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 14 (by decide))
    have size := chooseMemory o h.dest (by
      unfold Sched.R
      rw [same.regs 13,same.regs 14]
      exact cmp) size (by unfold Sched.R; rw [same.regs 13]; exact pos)
    have v := h.plain o g op2063e1 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2063c1+7) 0x2063e5 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have v := h.plain o g op2063e5 rfl (fun _ => (g.at2063e5 h.toPoint)) (by decide)
    have h : Segment f savedIndex (j2063c1+8) 0x2063e9 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 13 (by decide))
    have bytes := fileLeft o h.dest
    have v := h.plain o g op2063e9 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2063c1+9) 0x2063ec := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 13 (by decide))
    have v := h.plain o g op2063ec rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2063c1+10) (if cc (stage f.r (j2063c1+9)) 6 then 0x206370 else 0x2063ee) := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 13 (by decide))
    by_cases bss : cc (stage f.r (j2063c1+9)) 6 = true
    · rw [ite_eq_left bss] at h
      exact go206370 h tag size
    rw [ite_eq_right bss] at h
    have pos : 0 < (R f.r (j2063c1+10) 3).toNat :=
      ((bytes bss).move (v.2 3 (by decide))).1
    obtain ⟨same,cmp⟩ := cmp64RRStep o h.dest 0x49 0xdd (by decide) rfl b2063ee
    have v := h.plain o g op2063ee rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2063c1+11) 0x2063f1 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 13 (by decide))
    have size := chooseFile o h.dest (by
      unfold Sched.R
      rw [same.regs 13,same.regs 3]
      exact cmp) size (by unfold Sched.R; rw [same.regs 3]; exact pos)
    have v := h.plain o g op2063f1 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2063c1+12) 0x2063f5 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have v := h.plain o g op2063f5 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2063c1+13) 0x2063f8 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op2063f8 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2063c1+14) 0x2063fc := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op2063fc rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2063c1+15) 0x206406 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op206406 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2063c1+16) 0x206409 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op206409 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2063c1+17) 0x20640c := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op20640c rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2063c1+18) 0x206410 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have nonzero : R f.r (j2063c1+18) 3 ≠ 0 := by
      intro eq
      have pos : 0 < (R f.r (j2063c1+18) 3).toNat := size.1
      rw [eq] at pos
      exact (by decide : ¬ 0 < (0 : Word).toNat) pos
    have test : cc (stage f.r (j2063c1+19)) 4 = false :=
      (test64SelfStep o h.dest 0x48 0xdb (by decide) rfl rfl b206410).2.1.trans
        (decide_eq_false nonzero)
    have v := h.plain o g op206410 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2063c1+19) 0x206413 := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    have v := h.plain o g op206413 rfl (fun _ => trivial) (by decide)
    have h : Segment f savedIndex (j2063c1+20) (if cc (stage f.r (j2063c1+19)) 4 then 0x206399 else 0x206415) := v.1
    have tag := (v.2 15 (by decide)).trans tag
    have size := size.move (v.2 3 (by decide))
    rw [test,ite_eq_right (by decide)] at h
    exact go206415 h tag size
  exact go2063a6 start rfl

theorem runSegment (o : Ordinary f.r) (cb : RamfsReadCb f.r f.root depth file)
    (maps : UserMapPageCb f.r f.root) (g : LoadBodyAccess f depth file)
    (go2064f3 : Counted f 0x2064f3 6 savedIndex z) : Within f savedIndex 0x2062f9 z := by
  have go2064d3 : Within f savedIndex 0x2064d3 z := by
    intro j h
    have h : Segment f savedIndex (j+1) 0x2064d5 :=
      (h.plain o g op2064d3 rfl (fun _ => trivial) (by decide)).1
    have h : Segment f savedIndex (j+2) 0x2064d9 :=
      (h.plain o g op2064d5 rfl (fun _ => (g.at2064d5 h.toPoint)) (by decide)).1
    have h : Segment f savedIndex (j+3) 0x2064dc :=
      (h.plain o g op2064d9 rfl (fun _ => trivial) (by decide)).1
    have h : Segment f savedIndex (j+4) 0x2064df :=
      (h.plain o g op2064dc rfl (fun _ => trivial) (by decide)).1
    have h : Segment f savedIndex (j+5) 0x2064e3 :=
      (h.plain o g op2064df rfl (fun _ => (g.at2064df h.toPoint)) (by decide)).1
    have h : Segment f savedIndex (j+6) 0x2064e7 :=
      (h.plain o g op2064e3 rfl (fun _ => trivial) (by decide)).1
    have h : Segment f savedIndex (j+7) 0x2064eb :=
      (spill2064e7 o g h).1
    have h : Segment f savedIndex (j+8) 0x2064ef :=
      (h.plain o g op2064eb rfl (fun _ => (g.at2064eb h.toPoint)) (by decide)).1
    obtain ⟨out,eq⟩ := endSegment o g h
    exact go2064f3 out eq
  have go2064cb : Within f savedIndex 0x2064cb z := by
    intro j h
    have h : Segment f savedIndex (j+1) 0x2064d3 :=
      (spill2064cb o g h).1
    exact go2064d3 h
  have go2064c3 : Within f savedIndex 0x2064c3 z := by
    intro j h
    have h : Segment f savedIndex (j+1) 0x2064c5 :=
      (h.plain o g op2064c3 rfl (fun _ => trivial) (by decide)).1
    have h : Segment f savedIndex (j+2) 0x2064c9 :=
      (spill2064c5 o g h).1
    have h : Segment f savedIndex (j+3) 0x2064d3 :=
      (h.plain o g op2064c9 rfl (fun _ => trivial) (by decide)).1
    exact go2064d3 h
  have go2063a6 : Within f savedIndex 0x2063a6 z := chunkLoop o cb g go2064d3 go2064c3
  have go206360 : Within f savedIndex 0x206360 z := by
    intro j h
    have h : Segment f savedIndex (j+1) 0x206368 :=
      (spill206360 o g h).1
    have h : Segment f savedIndex (j+2) 0x20636b :=
      (h.plain o g op206368 rfl (fun _ => trivial) (by decide)).1
    have h : Segment f savedIndex (j+3) 0x2063a6 :=
      (h.plain o g op20636b rfl (fun _ => trivial) (by decide)).1
    exact go2063a6 h
  have go206340 : Within f savedIndex 0x206340 z := mapLoop o maps g go2064cb go206360
  have go2062f9 : Within f savedIndex 0x2062f9 z := by
    intro j h
    have h : Segment f savedIndex (j+1) 0x206300 :=
      (h.plain o g op2062f9 rfl (fun _ => (g.at2062f9 h.toPoint)) (by decide)).1
    have h : Segment f savedIndex (j+2) 0x206304 :=
      (spill206300 o g h).1
    have h : Segment f savedIndex (j+3) 0x20630b :=
      (h.plain o g op206304 rfl (fun _ => (g.at206304 h.toPoint)) (by decide)).1
    have h : Segment f savedIndex (j+4) 0x206312 :=
      (h.plain o g op20630b rfl (fun _ => (g.at20630b h.toPoint)) (by decide)).1
    have h : Segment f savedIndex (j+5) 0x206316 :=
      (spill206312 o g h).1
    have h : Segment f savedIndex (j+6) 0x20631d :=
      (h.plain o g op206316 rfl (fun _ => (g.at206316 h.toPoint)) (by decide)).1
    have h : Segment f savedIndex (j+7) 0x206320 :=
      (h.plain o g op20631d rfl (fun _ => trivial) (by decide)).1
    have h : Segment f savedIndex (j+8) 0x206327 :=
      (h.plain o g op206320 rfl (fun _ => trivial) (by decide)).1
    have h : Segment f savedIndex (j+9) 0x20632b :=
      (spill206327 o g h).1
    have h : Segment f savedIndex (j+10) 0x20632f :=
      (spill20632b o g h).1
    have h : Segment f savedIndex (j+11) 0x206333 :=
      (h.plain o g op20632f rfl (fun _ => trivial) (by decide)).1
    have h : Segment f savedIndex (j+12) 0x206336 :=
      (h.plain o g op206333 rfl (fun _ => trivial) (by decide)).1
    have h : Segment f savedIndex (j+13) (if cc (stage f.r (j+12)) 3 then 0x206360 else 0x206338) :=
      (h.plain o g op206336 rfl (fun _ => trivial) (by decide)).1
    rcases segmentCases h with hit | h
    · exact go206360 hit
    have h : Segment f savedIndex (j+14) 0x206340 :=
      (h.plain o g op206338 rfl (fun _ => trivial) (by decide)).1
    exact go206340 h
  exact @go2062f9

theorem nextSegment (o : Ordinary f.r) (g : LoadBodyAccess f depth file)
    (h : Point f k 0x2064fa) :
    (Point f (k+3) 0x2062e0 ∧ (R f.r (k+3) 6).toNat < 2^32 ∧
      R f.r (k+3) 6 = R f.r k 6) ∨ Point f (k+3) 0x206506 := by
  let atCount := (AddrMode.base 2 (.d8 0x10)).addr (stage f.r k) 0x2064fd
  let value := ramReadU32 (M f.r k) atCount
  have read : Changed f.r k f.root 0x2064fd 0 (num value.toNat) :=
    Dispatch.load32LowStep o h.dest 0 (.base 2 (.d8 0x10)) (by decide) rfl rfl
      b2064fa (a := atCount) rfl (g.at2064fa h)
  have hi : (R f.r (k+1) 0).toNat < 2^32 := by
    have cap : value.toNat < 2^32 := value.toBitVec.isLt
    unfold Sched.R
    rw [read.val,Transfer.wordNat (by omega)]
    exact cap
  have h₁ : Point f (k+1) 0x2064fd :=
    (h.step o op2064fa rfl (g.at2064fa h) (by decide) (by intro eq; cases eq)).1
  obtain ⟨_,cmp⟩ := cmp64RRStep o h₁.dest 0x48 0xc6 (by decide) rfl b2064fd
  have test : cc (stage f.r (k+2)) 2 =
      decide ((R f.r (k+1) 6).toNat < (R f.r (k+1) 0).toNat) := by
    rw [cc,cmp]
    rfl
  have a := h₁.step o op2064fd rfl trivial (by decide) (by intro eq; cases eq)
  have h₂ : Point f (k+2) 0x206500 := a.1
  have b := h₂.step o op206500 rfl trivial (by decide) (by intro eq; cases eq)
  have endPc : Point f (k+3) (if cc (stage f.r (k+2)) 2 then 0x2062e0 else 0x206506) := b.1
  simp only [test,decide_eq_true_eq] at endPc
  by_cases lt : (R f.r (k+1) 6).toNat < (R f.r (k+1) 0).toNat
  · rw [ite_eq_left lt] at endPc
    have eq : R f.r (k+3) 6 = R f.r (k+1) 6 :=
      (b.2 6 (by decide)).trans (a.2 6 (by decide))
    exact .inl ⟨endPc,by rw [eq]; omega,eq.trans (read.other 6 (by decide))⟩
  · rw [ite_eq_right lt] at endPc
    exact .inr endPc

theorem segmentCount (body : ∀ {j}, Point f j 0x2062e0 → (R f.r j 6).toNat < 2^32 →
    (∀ {l}, Point f l 0x2062e0 → (R f.r l 6).toNat < 2^32 →
      (R f.r j 6).toNat < (R f.r l 6).toNat → z) → z) :
    ∀ {j}, Point f j 0x2062e0 → (R f.r j 6).toNat < 2^32 → z := by
  have go (n : Nat) : ∀ {j}, Point f j 0x2062e0 → (R f.r j 6).toNat < 2^32 →
      2^32 - (R f.r j 6).toNat ≤ n → z := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro j h bound left
      exact body h bound fun next cap lt => ih next cap (by omega)
  exact fun {_} h bound => go (2^32) h bound (by omega)

theorem loadLoop (o : Ordinary f.r) (cb : RamfsReadCb f.r f.root depth file)
    (maps : UserMapPageCb f.r f.root) (g : LoadBodyAccess f depth file)
    (go20650a : From f 0x20650a z) (go206506 : From f 0x206506 z) :
    ∀ {j}, Point f j 0x2062e0 → (R f.r j 6).toNat < 2^32 → z := by
  refine segmentCount (z := z) ?_
  intro first start bound back
  let index := R f.r first 6
  change index.toNat < 2^32 at bound
  have go2064f3 : Counted f 0x2064f3 6 index z := by
    intro j h tag
    have v := h.step o op2064f3 rfl trivial (by decide) (by intro eq; cases eq)
    have h : Point f (j+1) 0x2064f5 := v.1
    have tag := (v.2 6 (by decide)).trans tag
    have v := h.step o op2064f5 rfl trivial (by decide) (by intro eq; cases eq)
    have h : Point f (j+2) (if cc (stage f.r (j+1)) 5 then 0x20650a else 0x2064f7) := v.1
    have tag := (v.2 6 (by decide)).trans tag
    rcases pointCases h with hit | h
    · exact go20650a hit
    have inc : Changed f.r (j+2) f.root 0x2064fa 6 (R f.r (j+2) 6+1) :=
      inc64Step o h.dest 0x48 0xc6 (by decide) rfl rfl b2064f7
    have tag : R f.r (j+3) 6 = index+1 := inc.val.trans (congrArg (·+1) tag)
    have h : Point f (j+3) 0x2064fa :=
      (h.step o op2064f7 rfl trivial (by decide) (by intro eq; cases eq)).1
    rcases nextSegment o g h with ⟨hit,hi,same⟩ | done
    · exact back hit hi (counterAdvance (same.trans tag) (by decide)
        (by change index.toNat + 1 < _; omega))
    exact go206506 done
  have go2062e0 : Counted f 0x2062e0 6 index z := by
    intro j h tag
    have v := h.step o op2062e0 rfl trivial (by decide) (by intro eq; cases eq)
    have h : Point f (j+1) 0x2062e3 := v.1
    have tag := (v.2 6 (by decide)).trans tag
    have v := h.step o op2062e3 rfl trivial (by decide) (by intro eq; cases eq)
    have h : Point f (j+2) 0x2062e8 := v.1
    have tag := (v.2 6 (by decide)).trans tag
    have v := h.step o op2062e8 rfl (g.at2062e8 h) (by decide) (by intro eq; cases eq)
    have h : Point f (j+3) 0x2062ef := v.1
    have tag := (v.2 6 (by decide)).trans tag
    have v := h.step o op2062ef rfl trivial (by decide) (by intro eq; cases eq)
    have h : Point f (j+4) (if cc (stage f.r (j+3)) 5 then 0x2064f3 else 0x2062f5) := v.1
    have tag := (v.2 6 (by decide)).trans tag
    rcases pointCases h with hit | h
    · exact go2064f3 hit tag
    have a := beginSegment o g h
    change R f.r (j+4) 6 = index at tag
    rw [tag] at a
    exact runSegment o cb maps g go2064f3 a
  exact go2062e0 start rfl

theorem loadBody (o : Ordinary f.r) (cb : RamfsReadCb f.r f.root depth file)
    (maps : UserMapPageCb f.r f.root) (g : LoadBodyAccess f depth file)
    (go20650e : From f 0x20650e z) : From f 0x2062c1 z := by
  have go20650a : From f 0x20650a z := by
    intro j h
    have h : Point f (j+1) 0x20650e :=
      (h.step o op20650a rfl (g.at20650a h) (by decide) (by intro eq; cases eq)).1
    exact go20650e h
  have go206506 : From f 0x206506 z := by
    intro j h
    have h : Point f (j+1) 0x206508 :=
      (h.step o op206506 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+2) 0x20650e :=
      (h.step o op206508 rfl trivial (by decide) (by intro eq; cases eq)).1
    exact go20650e h
  have go2062c1 : From f 0x2062c1 z := by
    intro j h
    have h : Point f (j+1) 0x2062c5 :=
      (h.step o op2062c1 rfl (g.at2062c1 h) (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+2) 0x2062c9 :=
      (h.step o op2062c5 rfl (g.at2062c5 h) (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+3) (if cc (stage f.r (j+2)) 4 then 0x206506 else 0x2062cf) :=
      (h.step o op2062c9 rfl trivial (by decide) (by intro eq; cases eq)).1
    rcases pointCases h with hit | h
    · exact go206506 hit
    have h : Point f (j+4) 0x2062d2 :=
      (h.step o op2062cf rfl trivial (by decide) (by intro eq; cases eq)).1
    have zero : Changed f.r (j+4) f.root 0x2062d4 6 0 :=
      xor32SelfStep o h.dest 0xf6 rfl rfl b2062d2
    have h : Point f (j+5) 0x2062d4 :=
      (h.step o op2062d2 rfl trivial (by decide) (by intro eq; cases eq)).1
    have a := h.step o op2062d4 rfl (g.at2062d4 h) (by decide) (by intro eq; cases eq)
    have h : Point f (j+6) 0x2062d8 := a.1
    have b := h.step o op2062d8 rfl trivial (by decide) (by intro eq; cases eq)
    have h : Point f (j+7) 0x2062e0 := b.1
    have init : R f.r (j+7) 6 = 0 :=
      (b.2 6 (by decide)).trans ((a.2 6 (by decide)).trans zero.val)
    exact loadLoop o cb maps g go20650a go206506 h (by rw [init]; decide)
  exact @go2062c1

def loadFrame (r : KernelRun) (k : Nat) (root : Word) (s : Slot) : Body .load :=
  ⟨r,root,k+8,bodyScope (R r k 4) (R r k 2) s⟩

theorem elf_load (o : Ordinary r) (cb : RamfsReadCb r root depth file)
    (maps : UserMapPageCb r root) (a : Entering r k root 0x2062b0 ret 6)
    (g : LoadAccess (loadFrame r k root s) depth file) :
    ∃ l, AbiReturn r k l root ret (R r k 4) (loadChanges s (R r k 4)) := by
  have pro : Prologue r k root ret 0x2062c1 72 :=
    enterSix o a 0x48 b2062b0 b2062b1 b2062b4 b2062b6 b2062b8 b2062ba b2062bc b2062bd
  have start : Point (loadFrame r k root s) (k+8) 0x2062c1 :=
    ⟨pro.dest,.refl,rfl, (by intro eq; cases eq),fun _ => pro.base⟩
  have hi : (R r k 4 - 48).toNat ≤ 0x1600000 :=
    Nat.le_trans pro.le (Nat.le_of_add_right_le a.stack.words.first.hi)
  have access := g.withFrame start hi pro.ptr
  refine loadBody (z := ∃ l, AbiReturn r k l root ret (R r k 4) (loadChanges s (R r k 4)))
    o cb maps access ?_ start
  intro j h
  have tr : Trail r (k+8) j (Phase.load.mask (bodyScope (R r k 4) (R r k 2) s)) := h.trail
  have out : Unwound r k j (j+8) root ret (R r j 0) :=
    leaveSix o h.dest 0x48 (h.ptr.trans pro.ptr)
      (savedFrame tr (by intro eq; cases eq) pro.words) a.low
      b20650e b206512 b206513 b206515 b206517 b206519 b20651b b20651c
  refine ⟨_,out.dest,out.ptr,out.saved,?_⟩
  exact ((trailOfFlow pro.flow (A := loadChanges s (R r k 4)) fun _ => Or.inl).trans
    (tr.widen (widenStack .load s (R r k 2) pro.le))).trans (trailStill out.steps)

end JobChannel.HTTPS.Agent.Low.ElfExec
