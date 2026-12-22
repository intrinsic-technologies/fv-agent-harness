import Harness.Proofs.HighPC4710Spec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4710
open JobChannel.Startup

structure Instruction (i stop : Nat) (raw : List UInt8) : Prop where
  pin : Slice image i raw
  size : siteLength i = raw.length
  interior : ∀ d : Fin (stop - (i+1)), siteLength (i+1+d.val) = 0

variable {r : KernelRun} {t i stop : Nat} {raw : List UInt8}

theorem Instruction.range (op : Instruction i stop raw)
    (step : Slice image i raw → siteLength i = raw.length → ExecutesSite r t i) :
    SiteRange r t i stop :=
  SiteRange.one (step op.pin op.size) op.interior

theorem op4710 : Instruction 0x4710 0x4713 [0x48, 0x01, 0xcf] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4713 : Instruction 0x4713 0x4718 [0xe8, 0xb0, 0xb9, 0xff, 0xff] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4718 : Instruction 0x4718 0x471b [0x48, 0x89, 0xc1] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op471b : Instruction 0x471b 0x471d [0x89, 0xda] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op471d : Instruction 0x471d 0x471f [0x31, 0xc0] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op471f : Instruction 0x471f 0x4722 [0x48, 0x39, 0xd1] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4722 : Instruction 0x4722 0x4725 [0x0f, 0x96, 0xc0] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4725 : Instruction 0x4725 0x4729 [0x48, 0x83, 0xc4, 0x08] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4729 : Instruction 0x4729 0x472a [0x5b] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op472a : Instruction 0x472a 0x472b [0x5d] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op472b : Instruction 0x472b 0x472c [0xc3] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩

theorem op472c : Instruction 0x472c 0x472d [0x55] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op472d : Instruction 0x472d 0x4730 [0x48, 0x89, 0xe5] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4730 : Instruction 0x4730 0x4732 [0x41, 0x57] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4732 : Instruction 0x4732 0x4734 [0x41, 0x56] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4734 : Instruction 0x4734 0x4736 [0x41, 0x55] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4736 : Instruction 0x4736 0x4738 [0x41, 0x54] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4738 : Instruction 0x4738 0x4739 [0x53] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4739 : Instruction 0x4739 0x473d [0x48, 0x83, 0xec, 0x68] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op473d : Instruction 0x473d 0x4740 [0x48, 0x89, 0xd3] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4740 : Instruction 0x4740 0x4742 [0x85, 0xff] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4742 : Instruction 0x4742 0x4744 [0x74, 0x40] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4744 : Instruction 0x4744 0x4747 [0x41, 0x89, 0xfc] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4747 : Instruction 0x4747 0x4749 [0x89, 0xf8] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4749 : Instruction 0x4749 0x474d [0x48, 0x8d, 0x04, 0x80] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op474d : Instruction 0x474d 0x4754 [0x4c, 0x8d, 0x2d, 0xfc, 0x2f, 0x8a, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4754 : Instruction 0x4754 0x4757 [0x45, 0x31, 0xff] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4757 : Instruction 0x4757 0x475d [0x41, 0x83, 0x7c, 0x85, 0x00, 0x02] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op475d : Instruction 0x475d 0x4763 [0x0f, 0x85, 0x41, 0x01, 0x00, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4763 : Instruction 0x4763 0x4766 [0x49, 0x89, 0xf6] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4766 : Instruction 0x4766 0x4769 [0x48, 0x85, 0xdb] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4769 : Instruction 0x4769 0x476b [0x74, 0x28] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op476b : Instruction 0x476b 0x476e [0x41, 0xff, 0xc4] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op476e : Instruction 0x476e 0x4773 [0x41, 0x8b, 0x4c, 0x85, 0x04] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4773 : Instruction 0x4773 0x477a [0xc7, 0x45, 0xd4, 0xff, 0xfd, 0xf1, 0xff] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op477a : Instruction 0x477a 0x477d [0x41, 0x39, 0xcc] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op477d : Instruction 0x477d 0x477f [0x75, 0x23] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op477f : Instruction 0x477f 0x4784 [0xe9, 0x20, 0x01, 0x00, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4784 : Instruction 0x4784 0x4787 [0x45, 0x31, 0xff] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4787 : Instruction 0x4787 0x478a [0x48, 0x85, 0xdb] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op478a : Instruction 0x478a 0x478e [0x41, 0x0f, 0x94, 0xc7] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op478e : Instruction 0x478e 0x4793 [0xe9, 0x11, 0x01, 0x00, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4793 : Instruction 0x4793 0x4798 [0x41, 0x8b, 0x4c, 0x85, 0x04] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4798 : Instruction 0x4798 0x479b [0x41, 0xff, 0xc4] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op479b : Instruction 0x479b 0x47a2 [0xc7, 0x45, 0xd4, 0xff, 0xfd, 0xfd, 0xff] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47a2 : Instruction 0x47a2 0x47a8 [0x41, 0xbf, 0x01, 0x00, 0x00, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47a8 : Instruction 0x47a8 0x47ab [0x41, 0x39, 0xcc] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47ab : Instruction 0x47ab 0x47b1 [0x0f, 0x83, 0xf3, 0x00, 0x00, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47b1 : Instruction 0x47b1 0x47b9 [0x48, 0x8d, 0x04, 0x85, 0x04, 0x00, 0x00, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47b9 : Instruction 0x47b9 0x47bc [0x4c, 0x01, 0xe8] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47bc : Instruction 0x47bc 0x47c0 [0x48, 0x89, 0x45, 0xc8] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47c0 : Instruction 0x47c0 0x47c2 [0x31, 0xc0] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47c2 : Instruction 0x47c2 0x47c5 [0x48, 0x85, 0xdb] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47c5 : Instruction 0x47c5 0x47c8 [0x0f, 0x94, 0xc0] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47c8 : Instruction 0x47c8 0x47cb [0x89, 0x45, 0xd0] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47cb : Instruction 0x47cb 0x47ce [0x44, 0x89, 0xe7] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47ce : Instruction 0x47ce 0x47d5 [0x48, 0x8d, 0xb5, 0x70, 0xff, 0xff, 0xff] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47d5 : Instruction 0x47d5 0x47da [0xe8, 0x21, 0xfc, 0xff, 0xff] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47da : Instruction 0x47da 0x47dc [0x85, 0xc0] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47dc : Instruction 0x47dc 0x47e2 [0x0f, 0x84, 0xbf, 0x00, 0x00, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47e2 : Instruction 0x47e2 0x47e5 [0x23, 0x45, 0xd4] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47e5 : Instruction 0x47e5 0x47eb [0x0f, 0x85, 0xb6, 0x00, 0x00, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47eb : Instruction 0x47eb 0x47ee [0x8b, 0x45, 0x94] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47ee : Instruction 0x47ee 0x47f2 [0x48, 0x8d, 0x04, 0x80] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47f2 : Instruction 0x47f2 0x47f8 [0x41, 0x83, 0x7c, 0x85, 0x00, 0x03] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47f8 : Instruction 0x47f8 0x47fe [0x0f, 0x85, 0xa3, 0x00, 0x00, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op47fe : Instruction 0x47fe 0x4803 [0x41, 0x8b, 0x7c, 0x85, 0x0c] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4803 : Instruction 0x4803 0x480a [0x48, 0x8d, 0x05, 0x66, 0x2f, 0x9e, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op480a : Instruction 0x480a 0x480d [0x48, 0x01, 0xc7] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op480d : Instruction 0x480d 0x4810 [0x4c, 0x89, 0xf6] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4810 : Instruction 0x4810 0x4815 [0xe8, 0xcb, 0xb8, 0xff, 0xff] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4815 : Instruction 0x4815 0x4817 [0x85, 0xc0] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4817 : Instruction 0x4817 0x481d [0x0f, 0x85, 0x84, 0x00, 0x00, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op481d : Instruction 0x481d 0x4820 [0x8b, 0x7d, 0xb4] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4820 : Instruction 0x4820 0x4825 [0xbe, 0x00, 0x00, 0x10, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4825 : Instruction 0x4825 0x4828 [0x8b, 0x55, 0xd0] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4828 : Instruction 0x4828 0x482d [0xe8, 0xb1, 0xfe, 0xff, 0xff] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op482d : Instruction 0x482d 0x482f [0x85, 0xc0] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op482f : Instruction 0x482f 0x4831 [0x74, 0x70] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4831 : Instruction 0x4831 0x4834 [0x48, 0x85, 0xdb] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4834 : Instruction 0x4834 0x4836 [0x74, 0x50] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4836 : Instruction 0x4836 0x4839 [0x8b, 0x45, 0xb8] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4839 : Instruction 0x4839 0x483c [0x48, 0x85, 0xc0] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op483c : Instruction 0x483c 0x483e [0x74, 0x15] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op483e : Instruction 0x483e 0x4842 [0x48, 0x8d, 0x0c, 0x80] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4842 : Instruction 0x4842 0x4848 [0x41, 0x83, 0x7c, 0x8d, 0x00, 0x02] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4848 : Instruction 0x4848 0x484a [0x75, 0x57] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op484a : Instruction 0x484a 0x484c [0xff, 0xc0] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op484c : Instruction 0x484c 0x4851 [0x41, 0x3b, 0x44, 0x8d, 0x04] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4851 : Instruction 0x4851 0x4853 [0x75, 0x4e] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4853 : Instruction 0x4853 0x4856 [0x8b, 0x45, 0xbc] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4856 : Instruction 0x4856 0x4859 [0x48, 0x85, 0xc0] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4859 : Instruction 0x4859 0x485b [0x74, 0x15] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op485b : Instruction 0x485b 0x485f [0x48, 0x8d, 0x0c, 0x80] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op485f : Instruction 0x485f 0x4865 [0x41, 0x83, 0x7c, 0x8d, 0x00, 0x02] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4865 : Instruction 0x4865 0x4867 [0x75, 0x3a] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4867 : Instruction 0x4867 0x4869 [0xff, 0xc0] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4869 : Instruction 0x4869 0x486e [0x41, 0x3b, 0x44, 0x8d, 0x04] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op486e : Instruction 0x486e 0x4870 [0x75, 0x31] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4870 : Instruction 0x4870 0x4873 [0x8b, 0x4d, 0xb4] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4873 : Instruction 0x4873 0x4876 [0x48, 0x89, 0xdf] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4876 : Instruction 0x4876 0x487b [0xbe, 0x07, 0x00, 0x00, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op487b : Instruction 0x487b 0x487d [0x31, 0xd2] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op487d : Instruction 0x487d 0x4882 [0xe8, 0x34, 0x00, 0x00, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4882 : Instruction 0x4882 0x4884 [0x85, 0xc0] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4884 : Instruction 0x4884 0x4886 [0x74, 0x1b] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4886 : Instruction 0x4886 0x4889 [0x44, 0x89, 0xe0] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4889 : Instruction 0x4889 0x488d [0x48, 0x8d, 0x04, 0x80] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op488d : Instruction 0x488d 0x4892 [0x45, 0x8b, 0x64, 0x85, 0x04] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4892 : Instruction 0x4892 0x4896 [0x48, 0x8b, 0x45, 0xc8] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4896 : Instruction 0x4896 0x4899 [0x44, 0x3b, 0x20] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4899 : Instruction 0x4899 0x489f [0x0f, 0x82, 0x2c, 0xff, 0xff, 0xff] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op489f : Instruction 0x489f 0x48a1 [0xeb, 0x03] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48a1 : Instruction 0x48a1 0x48a4 [0x45, 0x31, 0xff] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48a4 : Instruction 0x48a4 0x48a7 [0x44, 0x89, 0xf8] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48a7 : Instruction 0x48a7 0x48ab [0x48, 0x83, 0xc4, 0x68] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48ab : Instruction 0x48ab 0x48ac [0x5b] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48ac : Instruction 0x48ac 0x48ae [0x41, 0x5c] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48ae : Instruction 0x48ae 0x48b0 [0x41, 0x5d] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48b0 : Instruction 0x48b0 0x48b2 [0x41, 0x5e] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48b2 : Instruction 0x48b2 0x48b4 [0x41, 0x5f] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48b4 : Instruction 0x48b4 0x48b5 [0x5d] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48b5 : Instruction 0x48b5 0x48b6 [0xc3] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩

theorem op48b6 : Instruction 0x48b6 0x48b7 [0x55] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48b7 : Instruction 0x48b7 0x48ba [0x48, 0x89, 0xe5] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48ba : Instruction 0x48ba 0x48bc [0x41, 0x57] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48bc : Instruction 0x48bc 0x48be [0x41, 0x56] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48be : Instruction 0x48be 0x48c0 [0x41, 0x55] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48c0 : Instruction 0x48c0 0x48c2 [0x41, 0x54] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48c2 : Instruction 0x48c2 0x48c3 [0x53] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48c3 : Instruction 0x48c3 0x48c4 [0x50] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48c4 : Instruction 0x48c4 0x48c7 [0x45, 0x31, 0xe4] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48c7 : Instruction 0x48c7 0x48ca [0x83, 0x3f, 0x08] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48ca : Instruction 0x48ca 0x48d0 [0x0f, 0x84, 0xaf, 0x00, 0x00, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48d0 : Instruction 0x48d0 0x48d3 [0x41, 0x89, 0xce] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48d3 : Instruction 0x48d3 0x48d6 [0x41, 0x89, 0xd7] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48d6 : Instruction 0x48d6 0x48d9 [0x48, 0x89, 0xfb] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48d9 : Instruction 0x48d9 0x48dc [0x89, 0x75, 0xd4] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48dc : Instruction 0x48dc 0x48de [0x89, 0xc8] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48de : Instruction 0x48de 0x48e2 [0x48, 0x8d, 0x04, 0x80] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48e2 : Instruction 0x48e2 0x48e9 [0x48, 0x8d, 0x0d, 0x67, 0x2e, 0x8a, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48e9 : Instruction 0x48e9 0x48ed [0x8b, 0x7c, 0x81, 0x0c] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48ed : Instruction 0x48ed 0x48f4 [0x4c, 0x8d, 0x2d, 0x7c, 0x2e, 0x9e, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48f4 : Instruction 0x48f4 0x48f7 [0x4c, 0x01, 0xef] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48f7 : Instruction 0x48f7 0x48fc [0xe8, 0xcc, 0xb7, 0xff, 0xff] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48fc : Instruction 0x48fc 0x48ff [0x49, 0x89, 0xc1] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op48ff : Instruction 0x48ff 0x4902 [0x45, 0x31, 0xe4] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4902 : Instruction 0x4902 0x4907 [0xb8, 0x00, 0x00, 0x00, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4907 : Instruction 0x4907 0x490a [0x45, 0x85, 0xff] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op490a : Instruction 0x490a 0x490c [0x74, 0x23] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op490c : Instruction 0x490c 0x490f [0x44, 0x89, 0xf8] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op490f : Instruction 0x490f 0x4913 [0x48, 0x8d, 0x04, 0x80] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4913 : Instruction 0x4913 0x491a [0x48, 0x8d, 0x0d, 0x36, 0x2e, 0x8a, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op491a : Instruction 0x491a 0x491e [0x8b, 0x44, 0x81, 0x0c] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op491e : Instruction 0x491e 0x4921 [0x49, 0x01, 0xc5] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4921 : Instruction 0x4921 0x4924 [0x4c, 0x89, 0xef] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4924 : Instruction 0x4924 0x4927 [0x4d, 0x89, 0xcd] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4927 : Instruction 0x4927 0x492c [0xe8, 0x9c, 0xb7, 0xff, 0xff] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op492c : Instruction 0x492c 0x492f [0x4d, 0x89, 0xe9] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op492f : Instruction 0x492f 0x4932 [0x8d, 0x48, 0x01] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4932 : Instruction 0x4932 0x4935 [0x45, 0x85, 0xff] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4935 : Instruction 0x4935 0x4939 [0x41, 0x0f, 0x44, 0xcf] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4939 : Instruction 0x4939 0x493c [0x44, 0x01, 0xc9] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op493c : Instruction 0x493c 0x493f [0x83, 0xc1, 0x05] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op493f : Instruction 0x493f 0x4942 [0x8b, 0x53, 0x04] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4942 : Instruction 0x4942 0x4947 [0xbe, 0x00, 0x00, 0x10, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4947 : Instruction 0x4947 0x4949 [0x29, 0xd6] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4949 : Instruction 0x4949 0x494b [0x39, 0xf1] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op494b : Instruction 0x494b 0x494f [0x44, 0x8b, 0x45, 0xd4] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op494f : Instruction 0x494f 0x4951 [0x77, 0x2e] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4951 : Instruction 0x4951 0x4953 [0x8b, 0x33] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4953 : Instruction 0x4953 0x4956 [0x8d, 0x7e, 0x01] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4956 : Instruction 0x4956 0x4958 [0x89, 0x3b] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4958 : Instruction 0x4958 0x495c [0x48, 0x8d, 0x34, 0xb6] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op495c : Instruction 0x495c 0x4961 [0x44, 0x89, 0x44, 0xb3, 0x08] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4961 : Instruction 0x4961 0x4966 [0x44, 0x89, 0x7c, 0xb3, 0x0c] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4966 : Instruction 0x4966 0x496b [0x44, 0x89, 0x74, 0xb3, 0x10] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op496b : Instruction 0x496b 0x496f [0x89, 0x44, 0xb3, 0x14] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op496f : Instruction 0x496f 0x4974 [0x44, 0x89, 0x4c, 0xb3, 0x18] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4974 : Instruction 0x4974 0x4976 [0x01, 0xd1] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4976 : Instruction 0x4976 0x4979 [0x89, 0x4b, 0x04] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4979 : Instruction 0x4979 0x497f [0x41, 0xbc, 0x01, 0x00, 0x00, 0x00] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op497f : Instruction 0x497f 0x4982 [0x44, 0x89, 0xe0] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4982 : Instruction 0x4982 0x4986 [0x48, 0x83, 0xc4, 0x08] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4986 : Instruction 0x4986 0x4987 [0x5b] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4987 : Instruction 0x4987 0x4989 [0x41, 0x5c] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4989 : Instruction 0x4989 0x498b [0x41, 0x5d] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op498b : Instruction 0x498b 0x498d [0x41, 0x5e] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op498d : Instruction 0x498d 0x498f [0x41, 0x5f] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op498f : Instruction 0x498f 0x4990 [0x5d] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩
theorem op4990 : Instruction 0x4990 0x4991 [0xc3] :=
  ⟨sectionAt (by decide +kernel), rfl, by decide +kernel⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4710
