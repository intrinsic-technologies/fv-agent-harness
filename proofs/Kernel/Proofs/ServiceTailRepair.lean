import Kernel.Proofs.ServiceTailTriggers

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

namespace Shadow
variable {cfg : Ena.Config} {m : Ram} {s t u : Kernel.Proofs.Checked.Ena.Step cfg m}

private structure RepairFrame (s t : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  passive : Passive s t
  nic : t.nic = s.nic
  tail : Same cfg s.ram t.ram Reg.acqTail

private theorem RepairFrame.refl (s : Kernel.Proofs.Checked.Ena.Step cfg m) : RepairFrame s s :=
  ⟨.refl _,rfl,fun _ _ => rfl⟩

private theorem RepairFrame.safe (h : RepairFrame s t) (ok : Safe cfg s.nic s.ram) :
    Safe cfg t.nic t.ram :=
  ok.frame h.tail (congrArg Ena.Device.adminHead h.nic)

private theorem RepairFrame.written (s : Kernel.Proofs.Checked.Ena.Step cfg m) {off : Nat} (v : Nat)
    (ho : Ordinary off) (sep : off + 4 ≤ Reg.acqTail ∨ Reg.acqTail + 4 ≤ off) :
    RepairFrame s (setReg s off v) :=
  ⟨Passive.write s v ho,(write _ ho.1 v).1,untouched s ho.1 v (by decide) sep⟩

private theorem RepairFrame.trans (h : RepairFrame s t) (g : RepairFrame t u) :
    RepairFrame s u :=
  ⟨h.passive.trans g.passive,g.nic.trans h.nic,fun i hi => (g.tail i hi).trans (h.tail i hi)⟩

private theorem repair_word (s : Kernel.Proofs.Checked.Ena.Step cfg m) (off v : Nat)
    (ho : Ordinary off) (sep : off + 4 ≤ Reg.acqTail ∨ Reg.acqTail + 4 ≤ off)
    (bound : v < 2^32) (read : readReg s off = v) :
    let t := repair s off
    RepairFrame s t ∧ regWord cfg t.ram off 4 = v := by
  dsimp only [repair]
  rw [read]
  split
  · rename_i h
    unfold regCurrent at h
    rw [read,beq_iff_eq] at h
    exact ⟨.refl _,h⟩
  · exact ⟨.written s v ho sep,current s ho.1 bound⟩

private theorem repair_keep (s : Kernel.Proofs.Checked.Ena.Step cfg m) (off k : Nat) (ho : off + 4 ≤ barSize)
    (hk : k + 4 ≤ barSize) (sep : off + 4 ≤ k ∨ k + 4 ≤ off) :
    Same cfg s.ram (repair s off).ram k := by
  unfold repair
  split
  · exact fun _ _ => rfl
  · exact untouched s ho _ hk sep

private theorem repair_caps (s : Kernel.Proofs.Checked.Ena.Step cfg m) :
    let t := repair s Reg.caps
    RepairFrame s t ∧ regWord cfg t.ram Reg.caps 4 = cfg.caps :=
  repair_word s Reg.caps cfg.caps (by decide) (by decide)
    (by change 0x3028 < 2^32; decide) rfl

private theorem repair_status (s : Kernel.Proofs.Checked.Ena.Step cfg m)
    (caps : regWord cfg s.ram Reg.caps 4 = cfg.caps)
    (ver : regWord cfg s.ram Reg.ver 4 = cfg.ver)
    (ctrl : regWord cfg s.ram Reg.ctrlVer 4 = cfg.ctrlVer) :
    let t := repair s Reg.devSts
    RepairFrame s t ∧ Fixed cfg t.nic t.ram := by
  have sts := repair_word s Reg.devSts (status s.nic) (by decide) (by decide)
    (by unfold status; split <;> decide) rfl
  refine ⟨sts.1,fixed_iff.mpr ?_⟩
  rw [sts.1.nic]
  exact ⟨(repair_keep s Reg.devSts Reg.caps (by decide) (by decide) (by decide)).reg.trans caps,
    sts.2,(repair_keep s Reg.devSts Reg.ver (by decide) (by decide) (by decide)).reg.trans ver,
    (repair_keep s Reg.devSts Reg.ctrlVer (by decide) (by decide) (by decide)).reg.trans ctrl⟩

private theorem repair_fixed (s : Kernel.Proofs.Checked.Ena.Step cfg m) :
    let t := repair (repair (repair (repair s Reg.ver) Reg.ctrlVer) Reg.caps) Reg.devSts
    RepairFrame s t ∧ Fixed cfg t.nic t.ram := by
  let v := repair s Reg.ver
  let c := repair v Reg.ctrlVer
  let a := repair c Reg.caps
  have ver := repair_word s Reg.ver cfg.ver (by decide) (by decide)
    (by change 0xa < 2^32; decide) rfl
  have ctrl := repair_word v Reg.ctrlVer cfg.ctrlVer (by decide) (by decide)
    (by change 0x01000001 < 2^32; decide) rfl
  have caps := repair_caps c
  have keep := repair_keep v Reg.ctrlVer Reg.ver (by decide) (by decide) (by decide)
  have sts := repair_status a caps.2
    ((repair_keep c Reg.caps Reg.ver (by decide) (by decide) (by decide)).reg.trans
      (keep.reg.trans ver.2))
    ((repair_keep c Reg.caps Reg.ctrlVer (by decide) (by decide) (by decide)).reg.trans ctrl.2)
  exact ⟨((ver.1.trans ctrl.1).trans caps.1).trans sts.1,sts.2⟩

private theorem repair_head (s : Kernel.Proofs.Checked.Ena.Step cfg m) :
    let t := repair s Reg.acqTail
    Progress s t ∧ regCurrent t Reg.acqTail = true := by
  dsimp only [repair]
  split
  · rename_i ready
    exact ⟨.refl _,ready⟩
  · let v := 0
    have p : Progress s (setReg s Reg.acqTail v) :=
      (Stage.refl s).tail s.nic.adminHead v
    have valid : regCurrent (setReg s Reg.acqTail v) Reg.acqTail = true := by
      exact (tail_cur _).mpr (current s (by decide) (by decide))
    exact ⟨p,valid⟩

structure Rearmed (cfg : Ena.Config) (d : Ena.Device) (m : Ram) : Prop where
  events : barEvents cfg m = []
  fixed : Fixed cfg d m
  current : regCurrent (beginStep cfg d m) Reg.acqTail = true

theorem Rearmed.stage (h : Rearmed cfg s.nic s.ram) (p : Stage s t) :
    Rearmed cfg t.nic t.ram := by
  refine ⟨p.passive.quiet h.events,h.fixed.progress p.progress,?_⟩
  rw [tail_cur]
  change regWord cfg t.ram Reg.acqTail 4 = 0
  rw [(same_of_full (off := Reg.acqTail) p.bar (by decide)).reg]
  exact (tail_cur _).mp h.current

theorem repairs (s : Kernel.Proofs.Checked.Ena.Step cfg m) (events : barEvents cfg s.ram = []) :
    let t := repair (repair (repair (repair (repair s Reg.ver) Reg.ctrlVer) Reg.caps) Reg.devSts) Reg.acqTail
    Rearmed cfg t.nic t.ram ∧
      (Safe cfg s.nic s.ram → Coherent cfg t.ram Reg.acqTail) := by
  let b := repair (repair (repair (repair s Reg.ver) Reg.ctrlVer) Reg.caps) Reg.devSts
  have fixed := repair_fixed s
  have head := repair_head b
  have quiet := fixed.1.passive.quiet events
  exact ⟨⟨events_frame quiet head.1.bar,fixed.2.progress head.1,head.2⟩,
    fun h => head.1.tail (fixed.1.safe h) ((tail_cur _).mp head.2)⟩

theorem io_rearmed (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input) :
    let t := applyBar0Writes cfg d m i
    Rearmed cfg t.nic t.ram ∧
      (Coherent cfg m Reg.acqTail → Coherent cfg t.ram Reg.acqTail) := by
  let s := (barEvents cfg m).foldl handle (beginStep cfg d m)
  let a := finishRx (serviceControl s i) i
  let z := repair (repair (repair (repair (repair a Reg.ver) Reg.ctrlVer) Reg.caps) Reg.devSts) Reg.acqTail
  have done := triggers_drained cfg d m
  have p := deferred s i
  have q := repairs a (events_frame done.1 p.bar)
  have tx := (Stage.refl z).tx i
  have post := q.1.stage tx
  exact ⟨post,fun h => tx.passive.tail (q.2 (p.tail (done.2 h).safe))⟩

theorem service_rearmed (cfg : Ena.Config) (d : Ena.Device) (m : Ram)
    (i : Ena.Input) (f : Option ByteArray) :
    let io := applyBar0Writes cfg d m i
    let out := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i
    Rearmed cfg out.nic out.ram ∧
      (Coherent cfg m Reg.acqTail → Coherent cfg out.ram Reg.acqTail) := by
  let io := applyBar0Writes cfg d m i
  have rx := autonomous cfg io.nic io.ram f i
  have out := io_rearmed cfg d m i
  have good := Rearmed.stage (s := beginStep cfg io.nic io.ram) out.1 rx
  exact ⟨good,fun h => rx.passive.tail (out.2 h)⟩

end Shadow

end Kernel.Proofs.Direct.Service
