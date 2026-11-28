import Lean
import Frontiers

open Lean Elab Command

run_cmd do
  let studies : Array (String × Name × Array Name) := #[
    ("PulseComb", `PulseComb, #[``PulseComb.refocuses_iff_moments, ``PulseComb.refocusing_lengths,
      ``PulseComb.eight_round_optimum, ``PulseComb.eight_round_attainment, ``PulseComb.clock_sequence_pulses,
      ``PulseComb.eight_round_sequence_optimum, ``PulseComb.three_channel_census]),
    ("FieldTheory", `Frontiers.FieldTheory, #[``Frontiers.FieldTheory.twin_floquet,
      ``Frontiers.FieldTheory.anchored_difference, ``Frontiers.FieldTheory.boundary_separates,
      ``Frontiers.FieldTheory.gap_formula, ``Frontiers.FieldTheory.weak_contrast_equality,
      ``Frontiers.FieldTheory.strong_contrast_attainment, ``Frontiers.FieldTheory.short_probe_separates,
      ``Frontiers.FieldTheory.period_twelve_classification]),
    ("StatMech", `Frontiers.StatMech, #[``Frontiers.StatMech.orbit_counts,
      ``Frontiers.StatMech.rectangle_reconstruction, ``Frontiers.StatMech.square_three_probes,
      ``Frontiers.StatMech.square_anisotropic_classification, ``Frontiers.StatMech.square_witness_full_polynomial,
      ``Frontiers.StatMech.square_witness_local_response, ``Frontiers.StatMech.square_response_reconstruction]),
    ("Quantum", `Frontiers.Quantum, #[``Frontiers.Quantum.rank_two_edge_gap, ``Frontiers.Quantum.half_gap_sharp,
      ``Frontiers.Quantum.no_total_norm_gap, ``Frontiers.Quantum.sign_parity, ``Frontiers.Quantum.geometric_parameter,
      ``Frontiers.Quantum.even_code_optimum, ``Frontiers.Quantum.odd_code_optimum]),
    ("CubicClock", `Frontiers.CubicClock, #[``Frontiers.CubicClock.refocuses_iff_moments,
      ``Frontiers.CubicClock.length_spectrum, ``Frontiers.CubicClock.shortest_length,
      ``Frontiers.CubicClock.four_round_lower_bound, ``Frontiers.CubicClock.four_round_attainment,
      ``Frontiers.CubicClock.eight_round_lower_bound, ``Frontiers.CubicClock.eight_round_attainment,
      ``Frontiers.CubicClock.even_shortest_switches, ``Frontiers.CubicClock.single_phase_shortest_classification,
      ``Frontiers.CubicClock.single_phase_shortest_switches, ``Frontiers.CubicClock.three_phase_shortest_classification,
      ``Frontiers.CubicClock.three_phase_shortest_switches]),
    ("CubicSwitchBound", `Frontiers.CubicSwitchBound, #[``Frontiers.CubicSwitchBound.odd_rows_refocus,
      ``Frontiers.CubicSwitchBound.odd_rows_switches, ``Frontiers.CubicSwitchBound.odd_uniform_upper_bound,
      ``Frontiers.CubicSwitchBound.eleven_phase_switch_lower_bound, ``Frontiers.CubicSwitchBound.eleven_phase_shortest_switches]),
    ("IsingStrip", `Frontiers.IsingStrip, #[``Frontiers.IsingStrip.mirror_padding_collision,
      ``Frontiers.IsingStrip.mirror_padding_inequivalent, ``Frontiers.IsingStrip.square_dihedral_inequivalent,
      ``Frontiers.IsingStrip.padded_orbits_injective, ``Frontiers.IsingStrip.eight_probes_reconstruct,
      ``Frontiers.IsingStrip.physical_eight_probes_reconstruct, ``Frontiers.IsingStrip.projective_physical_probes_reconstruct,
      ``Frontiers.IsingStrip.no_context_free_replacement,
      ``Frontiers.IsingStrip.some_right_probe_separates]),
    ("StripResponse", `Frontiers.StripResponse, #[``Frontiers.StripResponse.fourth_coefficient,
      ``Frontiers.StripResponse.three_bond_readings, ``Frontiers.StripResponse.labelled_response_reconstruction,
      ``Frontiers.StripResponse.face_expansion_coefficient, ``Frontiers.StripResponse.face_expansion_partition]),
    ("SevenThreshold", `Frontiers.SevenThreshold, #[``Frontiers.SevenThreshold.balanced_certificate,
      ``Frontiers.SevenThreshold.interior_certificate, ``Frontiers.SevenThreshold.interior_quartic,
      ``Frontiers.SevenThreshold.interior_root_exists, ``Frontiers.SevenThreshold.interior_root_unique]),
    ("WernerSeven", `Frontiers.WernerSeven, #[``Frontiers.WernerSeven.seven_expansion,
      ``Frontiers.WernerSeven.seven_nonnegative, ``Frontiers.WernerSeven.one_copy_zero,
      ``Frontiers.WernerSeven.even_code_optimum, ``Frontiers.WernerSeven.odd_code_optimum])]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let environment ← getEnv
  let mut total := 0
  for (file, topic, required) in studies do
    let source ← IO.FS.readFile ("Frontiers/" ++ file ++ ".lean")
    let mut names : Array Name := #[]
    for line in source.splitOn "\n" do
      if line.startsWith "theorem " then
        let some shortName := (line.splitOn " ")[1]? | throwError "Unnamed theorem in {file}"
        let name := topic ++ shortName.toName
        unless (environment.find? name).any (fun info => info matches .thmInfo _) do
          throwError "Expected a compiled theorem at {name}"
        names := names.push name
    unless required.all names.contains do
      throwError "{topic} is missing a required headline theorem"
    for name in names do
      let dependencies ← collectAxioms name
      let unexpected := dependencies.filter fun dependency => !allowed.contains dependency
      unless unexpected.isEmpty do
        throwError "{name} depends on disallowed axioms {unexpected}"
      logInfo m!"{name}: {dependencies.qsort Name.lt}"
    logInfo m!"{topic}: {names.size} public theorem declarations checked"
    total := total + names.size
  logInfo m!"PASS: {total} public theorem declarations across {studies.size} modules"
