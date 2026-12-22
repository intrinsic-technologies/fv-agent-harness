import Kernel.Proofs.ServiceOpen

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec.Ena
set_option autoImplicit false

variable {cfg : Config} {m : Ram}

structure IoReplay (raw : Kernel.Spec.Ena.Step cfg m)
    (ref : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  nic : raw.nic = ref.nic
  mmio : raw.mmioWrites = ref.mmioWrites
  tx : raw.txFrames = ref.txFrames
  journal : raw.journal = ref.journal
  ram : raw.ram = ref.ram

structure RxReplay {n : Ram} (raw : Kernel.Spec.Ena.Step cfg m)
    (ref : Kernel.Proofs.Checked.Ena.Step cfg n) : Prop where
  nic : raw.nic = ref.nic
  rx : raw.rxFrames = ref.rxFrames
  journal : raw.journal = ref.journal
  ram : raw.ram = ref.ram

structure Replay (cfg : Config) (d : Device) (m : Ram) (f : Option ByteArray) (i : Input) :
    Prop where
  io : IoReplay (Kernel.Spec.Ena.applyBar0Writes cfg d m i)
    (Kernel.Proofs.Checked.Ena.applyBar0Writes cfg d m i)
  rx : let a := Kernel.Spec.Ena.applyBar0Writes cfg d m i
       let b := Kernel.Proofs.Checked.Ena.applyBar0Writes cfg d m i
       RxReplay (Kernel.Spec.Ena.deliverAsyncRx cfg a.nic a.ram f i)
         (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg b.nic b.ram f i)

theorem Replay.journal {d : Device} {f : Option ByteArray} {i : Input} (h : Replay cfg d m f i) :
    Kernel.Spec.Ena.deviceJournal cfg d m f i = Kernel.Proofs.Checked.Ena.deviceJournal cfg d m f i := by
  simp only [Kernel.Spec.Ena.deviceJournal,Kernel.Proofs.Checked.Ena.deviceJournal,
    h.io.journal,h.rx.journal]

end Kernel.Proofs.Direct.DmaRun
