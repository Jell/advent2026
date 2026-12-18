# -*- coding: utf-8 -*-

langs = Dir.glob('in_*').map { |d| d.gsub("in_", "") }.sort

solutions = {
  "Day 01" => { part1: "30132480", part2: "13971330" },
  "Day 02" => { part1: "3895", part2: "6337" },
  "Day 03" => { part1: "349", part2: "1862" },
  "Day 04" => { part1: "8135", part2: "1782" },
  "Day 05" => { part1: "21013", part2: "39895704" },
  "Day 06" => { part1: "215", part2: "37,52" },
  "Day 07" => { part1: "13317,17582", part2: "12080,15922" },
  "Day 08" => { part1: "wwqbhmqjcgmbhjcg", part2: "xxx" },
}

results = {}
langs.each do |lang|
  puts "## #{lang}"
  results[lang] = `cd in_#{lang} && make 2> /dev/null`
  puts results[lang]
end

table = [
  [""] + langs,
  [":---:"] * (langs.count + 1)
] + solutions.map do |day, parts|
  [day] + langs.map do |lang|
    if results[lang].include?("#{day} - Part 1: #{parts.fetch(:part1)}")
      "*"
    else
      ""
    end +
    if results[lang].include?("#{day} - Part 2: #{parts.fetch(:part2)}")
      "*"
    else
      ""
    end
  end
end

report = table.map { |line| "|" + line.map { |c| c.ljust(10) }.join("|") + "|" }.join("\n")

puts ""
puts ""
puts "Progress:"
puts ""
puts report

readme = File.read("README.md")
readme[/\|.*\|/m] = report.tr("*","⭐")
File.write("README.md", readme)
