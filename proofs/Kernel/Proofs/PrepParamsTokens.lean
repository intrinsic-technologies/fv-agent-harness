import Kernel.Proofs.PrepParamsDelimiter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {e : PlatformEnv} {xs : List UInt8}

def ToSeed (w : InitialWorld) (l : Loader) (e : PlatformEnv) (pc : Addr)
    (xs : List UInt8) : Prop :=
  ∃ n, ∀ {x y : View} {a : Addr}, Cursor l x pc a xs y →
    PrepCert.Cert w l n y (SeedInput l e x)

theorem Timed.run (h : Timed e xs) (seed : e.bootSeed.size = 32)
    (w : InitialWorld) (l : Loader) : ToSeed w l e 0x20af43 xs := by
  cases h with
  | absent zero =>
    refine ⟨3 + (3 + compareCost 6 false + 4),?_⟩
    intro x y a s
    exact (time_start s).bind fun _ t => time_absent t zero
  | @present ds digits =>
    obtain ⟨n,loop⟩ := digits.run w l
    refine ⟨3 + ((3 + compareCost 6 true + 6) +
      (n + (7 + (canonCost (6 + ds.length) + 11)))),?_⟩
    intro x y a s
    refine (time_start s).bind ?_
    intro z ready
    refine (time_present (e := e) (digits := ds) ready).bind ?_
    intro t start
    refine (loop (epoch_digit e) start).bind ?_
    intro u done
    refine (done.space (epoch_delimiter e ds)).bind ?_
    intro v check
    exact (check.canonical digits).bind fun _ valid => epoch_finish valid seed

theorem Clocked.run (h : Clocked e xs) (seed : e.bootSeed.size = 32)
    (w : InitialWorld) (l : Loader) : ToSeed w l e 0x20af15 xs := by
  cases h with
  | absent tail =>
    obtain ⟨n,rest⟩ := tail.run seed w l
    refine ⟨3 + compareCost 13 false + 2 + n,?_⟩
    intro x y a s
    exact (clock_absent s tail).bind fun _ t => rest t
  | present tail =>
    obtain ⟨n,rest⟩ := tail.run seed w l
    refine ⟨3 + compareCost 13 true + 5 + n,?_⟩
    intro x y a s
    exact (clock_present s tail seed).bind fun _ t => rest t

theorem Command.run (h : Command e xs) (seed : e.bootSeed.size = 32)
    (w : InitialWorld) (l : Loader) : ToSeed w l e 0x20aef9 xs := by
  cases h with
  | absent tail =>
    obtain ⟨n,rest⟩ := tail.run seed w l
    refine ⟨3 + compareCost 17 false + 4 + n,?_⟩
    intro x y a s
    exact (file_absent s tail).bind fun _ t => rest t
  | present tail =>
    obtain ⟨n,rest⟩ := tail.run seed w l
    refine ⟨3 + compareCost 17 true + 6 + n,?_⟩
    intro x y a s
    exact (file_present s tail seed).bind fun _ t => rest t

end Kernel.Proofs.Direct.PrepParams
